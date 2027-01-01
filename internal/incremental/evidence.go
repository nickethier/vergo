package incremental

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"runtime"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/native"
)

// This identifies the active checker revision and execution environment.
// It is diagnostic only. No match can authorize skipping a check.
var nativeBuild = "vergo/certificate/v1 " + runtime.Version() + " " + runtime.GOOS + "/" + runtime.GOARCH

// verifyArtifact uses the caller's shared deadline for lookup, search and
// rechecking. Only candidate bytes can cross the cache boundary.
func verifyArtifact(ctx context.Context, opts Options, req engine.Request, k engine.Kind) (Evidence, error) {
	e := Evidence{RequestID: req.ID, Kind: k}
	fail := func(err error) (Evidence, error) {
		return Evidence{RequestID: req.ID, Kind: k, Status: engine.Error, Reason: err.Error(), Reused: e.Reused}, err
	}
	if err := req.Validate(k); err != nil {
		return fail(fmt.Errorf("%w: %w", ErrInvalid, err))
	}
	if err := ctx.Err(); err != nil {
		return fail(err)
	}
	replay := req.Policy == engine.RequireReplay
	if (k == engine.Lean || replay) && opts.Lean == nil {
		return fail(errors.New("missing Lean adapter"))
	}
	format := native.Format
	var runner engine.Runner = native.Runner{}
	if k == engine.Lean {
		format, runner = leanengine.Format, opts.Lean
	}
	cached, err := loadArtifact(opts.CacheDir, req.Goal, format)
	if err != nil {
		return fail(err)
	}
	e.Reused = cached != nil
	var a engine.Attempt
	if e.Reused {
		// The stored artifact has no request, policy, provenance or verdict.
		a = req.Reply(k, engine.Candidate, "")
		a.Artifact = cached
	} else {
		a, err = engine.Execute(ctx, req, k, runner)
		if err != nil {
			return fail(fmt.Errorf("%w: %w", ErrInvalid, err))
		}
	}
	if err := ctx.Err(); err != nil {
		return fail(err)
	}
	if a.InvalidEvidence {
		return fail(fmt.Errorf("%w: %s", ErrInvalid, a.Reason))
	}
	e.Status, e.Reason, e.Witness = a.Status, a.Reason, a.Witness
	if a.Status != engine.Candidate {
		return e, nil
	}
	if a.Artifact.Format != format {
		return fail(fmt.Errorf("%w: unexpected artifact format", ErrInvalid))
	}
	wire := a.Artifact.Bytes
	switch {
	case replay:
		var c leanengine.ReplayCheck
		c, err = opts.Lean.Replay(ctx, req, wire, sha256.Sum256(wire))
		e.Replay, e.NativeBuild = &c, nativeBuild
	case k == engine.Lean:
		var c leanengine.Check
		c, err = opts.Lean.Check(ctx, req, a)
		e.Lean = &c
	default:
		var c certificate.Result
		c, err = certificate.Check(ctx, req.Goal, wire)
		e.Native, e.NativeBuild = &c, nativeBuild
	}
	if err != nil {
		if errors.Is(err, certificate.ErrInvalid) || errors.Is(err, leanengine.ErrInvalid) || errors.Is(err, leanengine.ErrReplay) {
			err = fmt.Errorf("%w: %w", ErrInvalid, err)
		}
		return fail(err)
	}
	if err := ctx.Err(); err != nil {
		return fail(err)
	}
	if !e.Reused {
		if err := saveArtifact(opts.CacheDir, req.Goal, *a.Artifact); err != nil {
			return fail(err)
		}
	}
	return e, nil
}
