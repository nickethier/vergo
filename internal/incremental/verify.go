package incremental

import (
	"context"
	"errors"
	"fmt"
	"strconv"
	"sync/atomic"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/logic"
)

var sequence atomic.Uint64

// Verify always starts from the caller's current selection and reviewed
// contracts. Hold both stable during the call. Go package loading is
// synchronous, so an expired deadline may be observed only on return.
func Verify(ctx context.Context, s Selection, opts Options) (Report, error) {
	// Multiple or implicit patterns still use full regeneration. Their graph
	// cannot be captured by a single CollectTest invocation.
	watch := opts.Session != nil && len(s.Patterns) == 1 && s.Patterns[0] != ""
	r, _, err := execute(ctx, s, opts, watch)
	return r, err
}

// VerifySnapshot returns the exact input manifest collected and rechecked
// around this verification. No caller-provided graph or digest is trusted.
func VerifySnapshot(ctx context.Context, s Selection, opts Options) (Report, evidence.Manifest, error) {
	if len(s.Patterns) != 1 || s.Patterns[0] == "" {
		return Report{Policy: opts.Policy, Decision: Unresolved}, evidence.Manifest{}, errors.New("select one package pattern")
	}
	return execute(ctx, s, opts, true)
}

func execute(ctx context.Context, s Selection, opts Options, watch bool) (Report, evidence.Manifest, error) {
	report := Report{Policy: opts.Policy, Decision: Unresolved}
	var manifest evidence.Manifest
	var observed *evidence.Manifest
	if watch {
		observed = &manifest
	}
	err := verify(ctx, s, opts, &report, observed)
	if err != nil {
		manifest = evidence.Manifest{}
		report.Decision = Unresolved
		if errors.Is(err, ErrInvalid) {
			report.Decision = Invalid
		}
	}
	return report, manifest, err
}

func verify(ctx context.Context, s Selection, opts Options, out *Report, manifest *evidence.Manifest) error {
	var kinds []engine.Kind
	switch opts.Policy {
	case engine.RequireNative, engine.RequireReplay:
		kinds = []engine.Kind{engine.Native}
	case engine.RequireLean:
		kinds = []engine.Kind{engine.Lean}
	case engine.RequireBoth:
		kinds = []engine.Kind{engine.Native, engine.Lean}
	default:
		return fmt.Errorf("%w: unknown policy %q", ErrInvalid, opts.Policy)
	}
	if opts.Policy != engine.RequireNative && opts.Lean == nil {
		return errors.New("policy requires a Lean adapter")
	}
	ctx, cancel := context.WithTimeout(ctx, opts.Budget)
	defer cancel()
	if err := ctx.Err(); err != nil {
		return err
	}
	var plan *condition.Plan
	var key analysisKey
	var err error
	if manifest != nil {
		*manifest, key, err = snapshot(s)
		if err != nil {
			return err
		}
		if opts.Session != nil {
			plan = opts.Session.lookup(key)
			out.AnalysisReused = plan != nil
		}
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if plan == nil {
		plan, err = condition.Generate(s.Dir, s.Run, s.Contracts, s.Patterns...)
		if err != nil {
			return err
		}
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if err := checkPlan(ctx, s, opts, plan, kinds, out); err != nil {
		return err
	}
	if manifest != nil {
		if err := validateSnapshot(s, key); err != nil {
			return err
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		if opts.Session != nil && !out.AnalysisReused {
			opts.Session.store(key, plan)
		}
	}
	return nil
}

// L1 closure validation has already ruled out cycles and missing nodes.
// Visit each distinct ID once while preserving every source occurrence.
func checkPlan(ctx context.Context, s Selection, opts Options, p *condition.Plan, kinds []engine.Kind, out *Report) error {
	out.Manifest = p.Manifest()
	out.Roots = p.Roots()
	queue := make([]logic.ID, 0, len(out.Roots))
	for _, root := range out.Roots {
		queue = append(queue, root.Claim.ID())
	}
	seen := make(map[logic.ID]bool)
	complete := len(queue) > 0
	deadline, _ := ctx.Deadline()
	for i := 0; i < len(queue); i++ {
		id := queue[i]
		if seen[id] {
			continue
		}
		seen[id] = true
		goal, origins := p.Lookup(id)
		if goal == nil {
			return fmt.Errorf("%w: missing obligation %x", ErrInvalid, id)
		}
		queue = append(queue, goal.Spec().Dependencies...)
		out.Claims = append(out.Claims, Claim{ID: id, Origins: origins})
		claim := &out.Claims[len(out.Claims)-1]
		for _, kind := range kinds {
			budget := time.Until(deadline)
			if err := ctx.Err(); err != nil {
				return err
			}
			if budget <= 0 {
				return context.DeadlineExceeded
			}
			allowed := kind
			if opts.Policy == engine.RequireReplay {
				allowed |= engine.Lean
			}
			req := engine.Request{
				ID:   "incremental-" + strconv.FormatUint(sequence.Add(1), 10),
				Goal: goal, Budget: budget, Allowed: allowed, Policy: opts.Policy,
			}
			ev, err := verifyArtifact(ctx, opts, req, kind)
			claim.Evidence = append(claim.Evidence, ev)
			if err != nil {
				return fmt.Errorf("%x: %w", id, err)
			}
			if ev.Status != engine.Candidate {
				complete = false
			} else if !bound(req, kind, ev) {
				return fmt.Errorf("%w: missing or mismatched check for %x", ErrInvalid, id)
			}
		}
		if len(claim.Evidence) == 2 {
			a, b := claim.Evidence[0].Status, claim.Evidence[1].Status
			if (a == engine.Witness && b == engine.Candidate) || (a == engine.Candidate && b == engine.Witness) {
				return fmt.Errorf("%w: conflicting results for %x", ErrInvalid, id)
			}
		}
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	// A hit reuses a validated, immutable plan only between two fresh
	// source snapshots. Cold runs retain the independent regeneration.
	if !out.AnalysisReused {
		if err := p.Validate(s.Dir, s.Run, s.Contracts, s.Patterns...); err != nil {
			if errors.Is(err, logic.ErrLimit) {
				return err
			}
			return fmt.Errorf("%w: current plan validation: %w", ErrInvalid, err)
		}
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if complete {
		out.Decision = Checked
	}
	return nil
}

// Enforce the requested evidence kind, including the distinction between
// an independent Lean check and replay of a specific native derivation.
func bound(r engine.Request, k engine.Kind, e Evidence) bool {
	if e.RequestID != r.ID || e.Kind != k {
		return false
	}
	id := r.Goal.ID()
	c := e.Lean
	if r.Policy == engine.RequireReplay {
		if e.Replay == nil || e.NativeBuild == "" || e.Replay.Native.ObligationID != id {
			return false
		}
		c = &e.Replay.Lean
	} else if k == engine.Native {
		return e.Native != nil && e.NativeBuild != "" && e.Native.ObligationID == id
	}
	return c != nil && c.RequestID == r.ID && c.ObligationID == id && c.Policy == r.Policy && c.LeanBuild != "" && c.Stats.Audit != ""
}
