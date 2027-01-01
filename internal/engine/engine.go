// Package engine defines the experimental handoff for a single validated
// obligation. Attempts never authorize a receipt or discharge dependencies.
package engine

import (
	"context"
	"errors"
	"fmt"
	"time"

	"github.com/nickethier/vergo/internal/logic"
)

type Kind uint8

const (
	Native Kind = 1 << iota
	Lean
)

type Policy string

const (
	RequireNative Policy = "native"
	RequireLean   Policy = "lean"
	RequireBoth   Policy = "both"
	RequireReplay Policy = "replay"
)

// Request belongs to one attempt. The planner assigns a fresh ID and
// remaining budget even on retries. Allowed is a mask of permitted engines.
// The policy describes eventual evidence, independent of candidate search.
type Request struct {
	ID      string
	Goal    *logic.Obligation
	Budget  time.Duration
	Allowed Kind
	Policy  Policy
}
type Status string

const (
	Candidate   Status = "candidate"
	Witness     Status = "witness"
	Unknown     Status = "unknown"
	Unsupported Status = "unsupported"
	Timeout     Status = "timeout"
	Cancelled   Status = "cancelled"
	Error       Status = "error"
)

// Artifact is an untrusted candidate in the issuing engine's format.
type Artifact struct {
	Format string
	Bytes  []byte
}
type Assignment struct{ Inputs []uint64 }
type Attempt struct {
	RequestID    string
	ObligationID logic.ID
	Engine       Kind
	Status       Status
	Artifact     *Artifact
	Witness      *Assignment
	Reason       string
	// InvalidEvidence distinguishes checker rejection during search from an
	// operational error. Only Error may carry this marker.
	InvalidEvidence bool
}

// Runner receives a deadline that includes worker startup and checking.
// Implementations must stop and reap outstanding work on cancellation.
type Runner interface {
	Run(context.Context, Request) Attempt
}

func (r Request) Reply(k Kind, status Status, reason string) Attempt {
	a := Attempt{RequestID: r.ID, Engine: k, Status: status, Reason: reason}
	if r.Goal != nil {
		a.ObligationID = r.Goal.ID()
	}
	return a
}

func (r Request) Validate(k Kind) error {
	if r.ID == "" || r.Goal == nil || len(r.Goal.Bytes()) == 0 || r.Budget <= 0 {
		return errors.New("invalid request identity, goal or budget")
	}
	if (k != Native && k != Lean) || r.Allowed & ^(Native|Lean) != 0 || r.Allowed&k == 0 {
		return errors.New("engine not allowed")
	}
	switch r.Policy {
	case RequireNative, RequireLean, RequireBoth, RequireReplay:
		return nil
	default:
		return errors.New("invalid evidence policy")
	}
}

// Validate checks framing and concrete model witnesses. Candidates still
// require independent checking. Witnesses still require Go replay.
func (a Attempt) Validate(r Request, k Kind) error {
	if err := r.Validate(k); err != nil {
		return err
	}
	if a.Engine != k || a.RequestID != r.ID || a.ObligationID != r.Goal.ID() {
		return errors.New("attempt binding mismatch")
	}
	if a.InvalidEvidence && a.Status != Error {
		return errors.New("evidence rejection requires error status")
	}
	switch a.Status {
	case Candidate:
		if a.Artifact != nil && a.Artifact.Format != "" && len(a.Artifact.Bytes) > 0 && a.Witness == nil && a.Reason == "" {
			return nil
		}
	case Witness:
		if a.Artifact == nil && a.Witness != nil && a.Reason == "" {
			ok, err := r.Goal.Eval(a.Witness.Inputs)
			if err == nil && !ok {
				return nil
			}
		}
	case Unknown, Unsupported, Timeout, Cancelled, Error:
		if a.Reason != "" && a.Artifact == nil && a.Witness == nil {
			return nil
		}
	}
	return fmt.Errorf("invalid %q attempt", a.Status)
}

// Execute bounds one synchronous call. A late reply cannot earn credit.
// The caller must keep the request and underlying goal stable until return.
func Execute(ctx context.Context, r Request, k Kind, runner Runner) (Attempt, error) {
	if err := r.Validate(k); err != nil {
		return Attempt{}, err
	}
	ctx, cancel := context.WithTimeout(ctx, r.Budget)
	defer cancel()
	stopped := func(err error) Attempt {
		if errors.Is(err, context.DeadlineExceeded) {
			return r.Reply(k, Timeout, err.Error())
		}
		return r.Reply(k, Cancelled, err.Error())
	}
	if err := ctx.Err(); err != nil {
		return stopped(err), nil
	}
	input := r
	goal := *r.Goal
	input.Goal = &goal
	a := runner.Run(ctx, input)
	if err := ctx.Err(); err != nil {
		return stopped(err), nil
	}
	if err := a.Validate(r, k); err != nil {
		return Attempt{}, err
	}
	if err := ctx.Err(); err != nil {
		return stopped(err), nil
	}
	return a, nil
}
