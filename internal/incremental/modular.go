package incremental

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strconv"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// VerifyModular regenerates both unfolded plans and rechecks their combined
// closure under the Lean policy. The cache stores only untrusted candidates.
// Hold the selected source and build environment stable through the call.
// A checked decision is experimental and never authorizes a receipt.
func VerifyModular(ctx context.Context, dir string, sel mc.Selection, opts Options) (out ModularReport, err error) {
	out.Policy = opts.Policy
	out.Decision = Unresolved
	defer func() {
		if errors.Is(err, ErrInvalid) {
			out.Decision = Invalid
		}
	}()
	if opts.Policy != engine.RequireLean {
		return out, fmt.Errorf("%w: modular verification requires independent Lean checks", ErrInvalid)
	}
	if opts.Lean == nil {
		return out, errors.New("modular verification requires a Lean adapter")
	}
	ctx, cancel := context.WithTimeout(ctx, opts.Budget)
	defer cancel()
	if err = ctx.Err(); err != nil {
		return out, err
	}
	impl, err := condition.Implementations(ctx, dir, sel)
	if err != nil {
		return out, err
	}
	out.Implementation, out.Scope = impl, impl.Scope
	callers, err := condition.Callers(ctx, dir, sel)
	if err != nil {
		return out, err
	}
	out.Callers = callers
	out.Manifest = slices.Concat(impl.Sources, callers.Sources)
	out.Binding, err = modularBinding(ctx, dir, opts, impl, callers)
	if err != nil {
		return out, err
	}
	for _, domain := range impl.Domains {
		if domain.Status != mc.Witnessed {
			return out, fmt.Errorf("domain of %v is %s", domain.Target, domain.Status)
		}
	}
	entries := slices.Concat(impl.Entries, callers.Entries)
	closure, err := logic.NewClosure(entries)
	if err != nil {
		return out, err
	}
	// Only implementation roots and explicit caller occurrences are roots.
	// Intermediate call checks in the implementation remain dependencies.
	roots := make(map[logic.Origin]logic.ID, len(impl.Roots))
	for _, r := range impl.Roots {
		roots[logic.Origin{Program: r.Owner.Package + "." + r.Owner.Name, Site: string(r.Kind) + " " + r.Clause}] = r.Claim
	}
	for _, e := range impl.Entries {
		if id, ok := roots[e.Origin]; ok && e.Claim.ID() == id {
			out.Roots = append(out.Roots, e)
			delete(roots, e.Origin)
		}
	}
	if len(out.Roots) != len(impl.Roots) {
		return out, fmt.Errorf("%w: inconsistent implementation roots", ErrInvalid)
	}
	out.Roots = append(out.Roots, callers.Entries...)
	if opts.CacheDir != "" {
		opts.CacheDir = filepath.Join(opts.CacheDir, fmt.Sprintf("modular-v1-%x", out.Binding))
	}
	complete, err := out.checkModular(ctx, opts, entries, closure)
	if err != nil {
		return out, err
	}
	// A source edit, including an edit that adds an obligation, invalidates
	// the decision even if the old closure checked successfully.
	if err = impl.Validate(ctx, dir, sel); err == nil {
		err = callers.Validate(ctx, dir, sel)
	}
	if err == nil {
		var current [32]byte
		current, err = modularBinding(ctx, dir, opts, impl, callers)
		if err == nil && current != out.Binding {
			err = errors.New("changed modular build environment")
		}
	}
	if ctx.Err() != nil {
		return out, ctx.Err()
	}
	if err != nil {
		if errors.Is(err, logic.ErrLimit) {
			return out, err
		}
		return out, fmt.Errorf("%w: modular plan validation: %w", ErrInvalid, err)
	}
	if complete {
		out.Decision = Checked
	}
	return out, nil
}

// Check every distinct canonical goal in dependency order. Shared goals
// retain their full provenance even when checked only once.
func (out *ModularReport) checkModular(ctx context.Context, opts Options, entries []logic.Located, closure *logic.Closure) (bool, error) {
	seen := map[logic.ID]bool{}
	complete := true
	deadline, _ := ctx.Deadline()
	for _, entry := range entries {
		id := entry.Claim.ID()
		if seen[id] {
			continue
		}
		seen[id] = true
		goal, origins := closure.Lookup(id)
		if err := ctx.Err(); err != nil {
			return false, err
		}
		budget := time.Until(deadline)
		if budget <= 0 {
			return false, context.DeadlineExceeded
		}
		req := engine.Request{ID: "modular-" + strconv.FormatUint(sequence.Add(1), 10), Goal: goal, Budget: budget, Allowed: engine.Lean, Policy: opts.Policy}
		ev, err := verifyArtifact(ctx, opts, req, engine.Lean)
		out.Claims = append(out.Claims, Claim{ID: id, Origins: origins, Evidence: []Evidence{ev}})
		if err != nil {
			return false, fmt.Errorf("%x: %w", id, err)
		}
		if ev.Status != engine.Candidate {
			complete = false
		} else if !bound(req, engine.Lean, ev) || ev.Lean.Environment != opts.Lean.Environment() {
			return false, fmt.Errorf("%w: missing or mismatched modular check for %x", ErrInvalid, id)
		}
	}
	return complete, ctx.Err()
}

// One namespace covers the entire selection. Even a logically identical
// caller cannot reuse artifacts after a callee IR or contract edit. Bind
// canonical bytes explicitly: obligation internals are private to logic.
func modularBinding(ctx context.Context, dir string, opts Options, impl *condition.ModularPlan, callers *condition.CallerPlan) ([32]byte, error) {
	var zero [32]byte
	if !reflect.DeepEqual(impl.Scope, callers.Inventory.Scope) || !reflect.DeepEqual(impl.Declarations, callers.Declarations) || len(callers.Inventory.Gaps) != 0 || len(impl.Domains) != len(impl.Declarations) {
		return zero, fmt.Errorf("%w: inconsistent modular selection", ErrInvalid)
	}
	programs := map[string][32]byte{}
	for _, s := range slices.Concat(impl.Sources, callers.Sources) {
		if prior, ok := programs[s.Program]; ok && prior != s.IR {
			return zero, fmt.Errorf("%w: changed implementation %s", ErrInvalid, s.Program)
		}
		programs[s.Program] = s.IR
	}
	// go/packages uses the selected module's Go command, which may differ
	// from the toolchain that built this verifier.
	cmd := exec.CommandContext(ctx, "go", "env", "-json", "GOVERSION", "GOROOT", "GOWORK", "GOMOD", "GOFLAGS", "GOEXPERIMENT",
		"CGO_ENABLED", "GO386", "GOAMD64", "GOARM", "GOARM64", "GOPPC64", "GOMIPS", "GOMIPS64", "GORISCV64", "GOWASM")
	cmd.Dir = dir
	cmd.Env = gotarget.Platform(impl.Scope.GOOS + "/" + impl.Scope.GOARCH).Environ()
	env, err := cmd.Output()
	if err != nil {
		return zero, err
	}
	h := sha256.New()
	enc := json.NewEncoder(h)
	if err := enc.Encode([]any{
		"vergo.modular.unfolded.v1", runtime.Version(), env, opts.Policy,
		lean.Toolchain, leanengine.Format, opts.Lean.Environment(), logic.LogicVersion, logic.SemanticsVersion,
		impl.Scope, impl.Sources, impl.Domains, impl.Roots,
		callers.Inventory, callers.Sources, callers.Occurrences, callers.Roots,
	}); err != nil {
		return zero, err
	}
	// Domain order is the generator's deterministic target order.
	for _, domain := range impl.Domains {
		d := impl.Declarations[domain.Target]
		if err := enc.Encode(d); err != nil {
			return zero, err
		}
		for _, clause := range d.Clauses {
			if err := enc.Encode(clause.Predicate.Bytes()); err != nil {
				return zero, err
			}
		}
	}
	for _, group := range [][]logic.Located{impl.Entries, callers.Entries} {
		if err := enc.Encode(len(group)); err != nil {
			return zero, err
		}
		for _, e := range group {
			if err := enc.Encode([]any{e.Origin, e.Claim.Bytes()}); err != nil {
				return zero, err
			}
		}
	}
	return [32]byte(h.Sum(nil)), nil
}
