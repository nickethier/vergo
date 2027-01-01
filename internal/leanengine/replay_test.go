package leanengine

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/certificate/testcases"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func replayRequest(id string, goal *logic.Obligation) engine.Request {
	return engine.Request{ID: id, Goal: goal, Allowed: engine.Native | engine.Lean, Policy: engine.RequireReplay, Budget: time.Minute}
}

// A bad input must fail before any attempt to launch Lean. Recompute
// the digest on mutated bytes to exercise the derivation checks too.
func TestReplayBinding(t *testing.T) {
	var a Adapter
	for _, tc := range testcases.Cases() {
		req := replayRequest(tc.Name, tc.Goal)
		digest := sha256.Sum256(tc.Wire)
		_, err := certificate.Check(t.Context(), tc.Goal, tc.Wire)
		if (err == nil) != tc.Valid {
			t.Fatalf("%s native: %v", tc.Name, err)
		}
		if tc.Valid {
			digest[0] ^= 1
		}
		got, err := a.Replay(t.Context(), req, tc.Wire, digest)
		if !errors.Is(err, ErrReplay) || got != (ReplayCheck{}) {
			t.Fatalf("%s: %+v %v", tc.Name, got, err)
		}
		if !tc.Valid {
			continue
		}
		ctx, cancel := context.WithCancel(t.Context())
		cancel()
		digest = sha256.Sum256(tc.Wire)
		if _, err := a.Replay(ctx, req, tc.Wire, digest); !errors.Is(err, context.Canceled) {
			t.Fatal(err)
		}
		for _, k := range []engine.Kind{engine.Native, engine.Lean} {
			req.Allowed = k
			if _, err := a.Replay(t.Context(), req, tc.Wire, digest); err == nil {
				t.Fatal("missing engine permission")
			}
		}
	}
}

func TestLeanReplay(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("requires Lean 4.22.0")
	}
	modes := []Mode{Persistent}
	trials := 1
	if os.Getenv("VERGO_L6") != "" {
		modes = []Mode{Fresh, Persistent}
		trials = 3
	}
	for _, mode := range modes {
		t.Run(string(mode), func(t *testing.T) {
			start := time.Now()
			a, err := New(t.Context(), mode)
			if err != nil {
				t.Fatal(err)
			}
			defer a.Close()
			t.Logf("setup %v", time.Since(start))
			corpus := testcases.Cases()
			for trial := range trials {
				for i, tc := range corpus {
					if !tc.Valid {
						continue
					}
					req := replayRequest(fmt.Sprintf("%s-%d-%d", mode, trial, i), tc.Goal)
					digest := sha256.Sum256(tc.Wire)
					start = time.Now()
					got, err := a.Replay(t.Context(), req, tc.Wire, digest)
					wall := time.Since(start)
					if err != nil {
						t.Fatalf("%s: %v", tc.Name, err)
					}
					c := got.Lean
					if c.RequestID != req.ID || c.ObligationID != tc.Goal.ID() || c.Environment != a.env || c.LeanBuild != build || c.Policy != engine.RequireReplay || c.Stats.Audit == "" || got.Native.ObligationID != c.ObligationID || got.Native.ArtifactDigest != digest {
						t.Fatalf("unbound result %+v", got)
					}
					steps, err := decodeReplay(t.Context(), tc.Goal, tc.Wire)
					if err != nil {
						t.Fatal(err)
					}
					proof, err := renderReplay(t.Context(), tc.Goal, steps)
					if err != nil || sha256.Sum256([]byte(proof)) != c.ArtifactDigest {
						t.Fatal("artifact mismatch", err)
					}
					independent, err := render(tc.Goal)
					if err != nil || proof == independent {
						t.Fatal("independent proof substituted", err)
					}
					t.Logf("trial=%d case=%q steps=%d bytes=%d wall=%v launch=%v proof=%v audit=%v", trial, tc.Name, len(steps), len(proof), wall, c.Stats.Launch, c.Stats.Proof, c.Stats.KernelAudit)
				}
			}
			if mode == Persistent {
				checkGenerated(t, a)
			}
		})
	}
}

// Drive the full source-to-replay path without letting search, including
// independent Lean search, supply a missing certificate.
func checkGenerated(t *testing.T, a *Adapter) {
	t.Helper()
	const dir = "../proofbench/testdata/scalar"
	p, err := condition.Generate(dir, nil, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	if err = p.Validate(dir, nil, nil, "."); err != nil {
		t.Fatal(err)
	}
	n := 0
	for _, root := range p.Roots() {
		r := replayRequest(root.Origin.Program, root.Claim)
		ctx, cancel := context.WithTimeout(t.Context(), r.Budget)
		defer cancel()
		candidate, err := engine.Execute(ctx, r, engine.Native, native.Runner{})
		if err != nil {
			t.Fatal(err)
		}
		if candidate.Status != engine.Candidate {
			continue
		}
		wire := candidate.Artifact.Bytes
		checked, err := certificate.Check(ctx, r.Goal, wire)
		if err != nil {
			t.Fatal(err)
		}
		got, err := a.Replay(ctx, r, wire, checked.ArtifactDigest)
		if err != nil || got.Native != checked {
			t.Fatal(r.ID, err)
		}
		n++
	}
	if n != 3 {
		t.Fatalf("expected three L5 candidates, got %d", n)
	}

	// Keep the true inverse theorem but damage the proof of its first
	// equality. The worker must not substitute its independent tactic.
	tc := testcases.Cases()[0]
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	steps, err := decodeReplay(ctx, tc.Goal, tc.Wire)
	if err != nil {
		t.Fatal(err)
	}
	artifact, err := renderReplay(ctx, tc.Goal, steps)
	if err != nil {
		t.Fatal(err)
	}
	broken := strings.Replace(artifact, "BitVec.add_sub_cancel x0 x1", "Eq.refl x0", 1)
	if broken == artifact {
		t.Fatal("missing cancellation lemma")
	}
	if _, err := a.exchange(ctx, "bad-step", tc.Goal.ID(), broken); !errors.Is(err, errUnknown) {
		t.Fatalf("bad intermediate proof: %v", err)
	}

	// Test below the generated-input boundary. Even a closed true goal
	// must fail if the worker uses an unapproved compiler axiom.
	if _, err := a.exchange(ctx, "forbidden", logic.ID{}, "Eq Bool.true Bool.true\tby native_decide"); err == nil || !strings.Contains(err.Error(), "unapproved axiom") || a.worker != nil {
		t.Fatalf("bad audit or worker retirement: %v", err)
	}
}

func BenchmarkReplayPreparation(b *testing.B) {
	for _, tc := range testcases.Cases() {
		if !tc.Valid {
			continue
		}
		b.Run(tc.Name+"/native", func(b *testing.B) {
			ctx := b.Context()
			for b.Loop() {
				if _, err := certificate.Check(ctx, tc.Goal, tc.Wire); err != nil {
					b.Fatal(err)
				}
			}
		})
		b.Run(tc.Name+"/prepare", func(b *testing.B) {
			ctx := b.Context()
			for b.Loop() {
				steps, err := decodeReplay(ctx, tc.Goal, tc.Wire)
				if err != nil {
					b.Fatal(err)
				}
				if _, err = renderReplay(ctx, tc.Goal, steps); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
}
