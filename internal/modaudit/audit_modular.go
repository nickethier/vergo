// Package modaudit experimentally checks current modular plans with Lean.
// No result from this package authorizes a production verification receipt.
package modaudit

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// AuditModular regenerates the plan before checking the full closure. A
// successful audit does not establish that the declared domain is nonempty.
func AuditModular(ctx context.Context, dir string, sel mc.Selection, plan *condition.ModularPlan) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if plan == nil {
		return errors.New("nil modular plan")
	}
	if err := plan.Validate(ctx, dir, sel); err != nil {
		return err
	}
	return auditEntries(ctx, plan.Entries)
}

// Only call with entries from an independently validated plan. NewClosure
// checks dependency order, equal bytes for duplicate IDs and common width.
// Process the entire sequence, so each dependency earns its own check
// before its users. A dependency never adds hypotheses to a request.
func auditEntries(ctx context.Context, entries []logic.Located) (err error) {
	closure, err := logic.NewClosure(entries)
	if err != nil {
		return err
	}
	setup, cancel := context.WithTimeout(ctx, 90*time.Second)
	adapter, err := leanengine.New(setup, leanengine.Persistent)
	cancel()
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, adapter.Close()) }()
	checked := map[logic.ID]bool{}
	for i, entry := range entries {
		id := entry.Claim.ID()
		if checked[id] {
			continue
		}
		goal, _ := closure.Lookup(id)
		req := engine.Request{ID: fmt.Sprintf("modular-%d-%x", i, id), Goal: goal, Allowed: engine.Lean, Policy: engine.RequireLean, Budget: 90 * time.Second}
		if err := auditClaim(ctx, adapter, req); err != nil {
			return fmt.Errorf("%s %s: %w", entry.Origin.Program, entry.Origin.Site, err)
		}
		checked[id] = true
	}
	return ctx.Err()
}

func auditClaim(ctx context.Context, adapter *leanengine.Adapter, req engine.Request) error {
	ctx, cancel := context.WithTimeout(ctx, req.Budget)
	defer cancel()
	attempt, err := engine.Execute(ctx, req, engine.Lean, adapter)
	if err != nil {
		return err
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if attempt.Status != engine.Candidate {
		return fmt.Errorf("Lean %s: %s", attempt.Status, attempt.Reason)
	}
	evidence, err := adapter.Check(ctx, req, attempt)
	if err != nil {
		return err
	}
	if evidence.RequestID != req.ID || evidence.ObligationID != req.Goal.ID() || evidence.Policy != req.Policy ||
		evidence.ArtifactDigest != sha256.Sum256(attempt.Artifact.Bytes) || evidence.Stats.Audit == "" {
		return errors.New("mismatched Lean evidence")
	}
	return ctx.Err()
}
