package leanengine

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
)

// The integration and timing suite is opt-in because the ordinary Go lane
// must also work on hosts with no Lean installation.
func TestScalarModes(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean 4.22.0")
	}
	const dir = "../proofbench/testdata/scalar"
	plan, err := condition.Generate(dir, nil, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	if err := plan.Validate(dir, nil, nil, "."); err != nil {
		t.Fatal(err)
	}
	roots := plan.Roots()
	if len(roots) != 6 {
		t.Fatal("missing scalar roots")
	}
	for _, mode := range []Mode{Fresh, Persistent} {
		start := time.Now()
		a, err := New(t.Context(), mode)
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%s setup %v env %x", mode, time.Since(start), a.env)
		t.Cleanup(func() { a.Close() })
		for trial := range 3 {
			for _, r := range roots {
				_, name, _ := strings.Cut(r.Origin.Program, "scalar.")
				id := fmt.Sprintf("%s-%s-%d", mode, name, trial)
				req := engine.Request{ID: id, Goal: r.Claim, Budget: 90 * time.Second, Allowed: engine.Lean, Policy: engine.RequireLean}
				ctx, cancel := context.WithTimeout(t.Context(), req.Budget)
				start := time.Now()
				result, err := engine.Execute(ctx, req, engine.Lean, a)
				wall := time.Since(start)
				if err != nil {
					t.Fatal(err)
				}
				if name == "RuleOverflow" {
					if result.Status != engine.Unknown {
						t.Fatalf("%s: %+v", id, result)
					}
					t.Logf("%s unknown %v", id, wall)
				} else {
					if result.Status != engine.Candidate {
						t.Fatalf("%s: %+v", id, result)
					}
					start = time.Now()
					evidence, err := a.Check(ctx, req, result)
					if err != nil || evidence.ArtifactDigest != sha256.Sum256(result.Artifact.Bytes) || evidence.ObligationID != req.Goal.ID() || evidence.Policy != req.Policy || evidence.Environment != a.env || evidence.Stats.Audit == "" {
						t.Fatalf("%s: %+v %v", id, evidence, err)
					}
					s := evidence.Stats
					t.Logf("%s candidate %v replay %v launch %v proof %v audit %v", id, wall, time.Since(start), s.Launch, s.Proof, s.KernelAudit)
				}
				cancel()
			}
			slices.Reverse(roots)
		}
		if err := a.Close(); err != nil {
			t.Fatal(err)
		}
	}
}

// Only this test reaches below the generated-artifact boundary. The second
// proof would work if the first request's checked declaration leaked.
func TestIsolatedBase(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean 4.22.0")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 120*time.Second)
	defer cancel()
	for _, mode := range []Mode{Fresh, Persistent} {
		a, err := New(ctx, mode)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { a.Close() })
		r := example(t, true)
		c, e := engine.Execute(ctx, r, engine.Lean, a)
		if e != nil || c.Status != engine.Candidate {
			t.Fatalf("assumed: %+v %v", c, e)
		}
		target, _, _ := strings.Cut(string(c.Artifact.Bytes), "\t")
		previous := a.worker
		if _, err = a.exchange(ctx, "leak", r.Goal.ID(), target+"\tby exact checked"); err != errUnknown {
			t.Fatalf("leak probe: %v", err)
		}
		if mode == Persistent && (previous == nil || a.worker != previous) {
			t.Fatal("probe ran in a different worker")
		}
		r = example(t, false)
		c, e = engine.Execute(ctx, r, engine.Lean, a)
		if e != nil || c.Status != engine.Unknown {
			t.Fatalf("unconditional: %+v %v", c, e)
		}
		if _, err = a.exchange(ctx, "forbidden", r.Goal.ID(), "Eq Bool.true Bool.true\tby native_decide"); err == nil || !strings.Contains(err.Error(), "unapproved axiom") {
			t.Fatalf("native decision audit: %v", err)
		}
		if a.worker != nil {
			t.Fatal("retained worker after audit violation")
		}
		if e := a.Close(); e != nil {
			t.Fatal(e)
		}
	}
}
