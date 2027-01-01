// Package leanengine checks generated L1 goals in a private Lean process.
// It does not accept arbitrary Lean, check dependencies, or issue receipts.
package leanengine

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

type Mode string

const (
	Fresh      Mode = "fresh"
	Persistent Mode = "persistent"
)

type Adapter struct {
	mode     Mode
	dir, exe string
	env      [32]byte
	gate     chan struct{}
	closed   bool
	worker   *worker
	serial   uint64
}

// New prepares a single trusted installation outside the per-goal budget.
// Each request pays for launching any process it needs.
func New(ctx context.Context, mode Mode) (*Adapter, error) {
	if mode != Fresh && mode != Persistent {
		return nil, fmt.Errorf("invalid mode")
	}
	dir, err := os.MkdirTemp("", "vergo-lean-")
	if err != nil {
		return nil, err
	}
	exe, env, err := prepare(ctx, dir)
	if err != nil {
		os.RemoveAll(dir)
		return nil, err
	}
	a := &Adapter{mode: mode, dir: dir, exe: exe, env: env, gate: make(chan struct{}, 1)}
	a.gate <- struct{}{}
	return a, nil
}

func (a *Adapter) Close() error {
	<-a.gate
	defer func() { a.gate <- struct{}{} }()
	if a.closed {
		return nil
	}
	a.closed = true
	a.stop()
	return os.RemoveAll(a.dir)
}

type Stats struct {
	Launch, Proof, KernelAudit time.Duration
	Audit                      string
}

type Check struct {
	RequestID                   string
	ObligationID                logic.ID
	ArtifactDigest, Environment [32]byte
	LeanBuild                   string
	Policy                      engine.Policy
	Stats                       Stats
}

// ErrInvalid marks a rejected artifact or audit, distinct from an
// unavailable worker, exhausted budget or unsuccessful search.
var ErrInvalid = errors.New("invalid Lean evidence")

var errUnknown = errors.New("Lean did not find a proof")

func parse(line, token string, s *Stats) error {
	parts := strings.Split(line, "\t")
	if parts[0] != token {
		return fmt.Errorf("stale Lean reply")
	}
	if len(parts) == 2 && parts[1] == "unknown" {
		return errUnknown
	}
	if len(parts) != 5 || parts[1] != "checked" {
		return fmt.Errorf("invalid Lean reply")
	}
	for i, d := range []*time.Duration{&s.Proof, &s.KernelAudit} {
		n, e := strconv.ParseUint(parts[i+2], 10, 63)
		if e != nil {
			return e
		}
		*d = time.Duration(n)
	}
	if err := check.AuditChecked(parts[4]); err != nil {
		return fmt.Errorf("%w: %w", ErrInvalid, err)
	}
	s.Audit = parts[4]
	return nil
}

// Run searches with the fixed proof script and only offers an artifact
// after the tactic, kernel check and axiom audit have succeeded.
func (a *Adapter) Run(ctx context.Context, r engine.Request) engine.Attempt {
	fail := func(status engine.Status, err error) engine.Attempt { return r.Reply(engine.Lean, status, err.Error()) }
	if err := r.Validate(engine.Lean); err != nil {
		return fail(engine.Error, err)
	}
	text, err := render(r.Goal)
	if err != nil {
		return fail(engine.Unsupported, err)
	}
	if _, err = a.exchange(ctx, r.ID, r.Goal.ID(), text); err != nil {
		switch {
		case errors.Is(err, errUnknown):
			return fail(engine.Unknown, err)
		case errors.Is(err, context.DeadlineExceeded):
			return fail(engine.Timeout, err)
		case errors.Is(err, context.Canceled):
			return fail(engine.Cancelled, err)
		default:
			failure := fail(engine.Error, err)
			failure.InvalidEvidence = errors.Is(err, ErrInvalid)
			return failure
		}
	}
	result := r.Reply(engine.Lean, engine.Candidate, "")
	result.Artifact = &engine.Artifact{Format: Format, Bytes: []byte(text)}
	return result
}

// Check reconstructs the entire allowed artifact from an independent
// request, then runs it again. No producer text ever reaches the worker.
// Supply the remaining end-to-end deadline through ctx.
func (a *Adapter) Check(ctx context.Context, r engine.Request, c engine.Attempt) (Check, error) {
	if err := c.Validate(r, engine.Lean); err != nil {
		return Check{}, fmt.Errorf("%w: %w", ErrInvalid, err)
	}
	if c.Status != engine.Candidate || c.Artifact.Format != Format {
		return Check{}, fmt.Errorf("%w: expected Lean candidate", ErrInvalid)
	}
	ctx, cancel := context.WithTimeout(ctx, r.Budget)
	defer cancel()
	text, err := render(r.Goal)
	if err != nil {
		return Check{}, err
	}
	if !bytes.Equal([]byte(text), c.Artifact.Bytes) {
		return Check{}, fmt.Errorf("%w: wrong Lean artifact", ErrInvalid)
	}
	stats, err := a.exchange(ctx, r.ID, r.Goal.ID(), text)
	if err != nil {
		return Check{}, err
	}
	if ctx.Err() != nil {
		return Check{}, ctx.Err()
	}
	return Check{r.ID, r.Goal.ID(), sha256.Sum256([]byte(text)), a.env, build, r.Policy, stats}, nil
}
