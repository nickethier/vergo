package incremental

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/native"
)

func callerSelection(t *testing.T) Selection {
	t.Helper()
	dir := t.TempDir()
	for f, body := range map[string]string{
		"go.mod": "module example.org/caller\n\ngo 1.26\n",
		"caller_test.go": `package caller
func Add(x,y uint8) uint8 { return x+y }
func RuleFirst(x,y uint8) bool { return Add(x,y)-y == x }
func RuleSecond(x,y uint8) bool { return Add(x,y)-y == x }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, f), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return Selection{Dir: dir, Patterns: []string{"."}, Contracts: []condition.Requires{{Program: "example.org/caller.Add", Label: "inputs", Predicate: predicate(t, 0)}}}
}

func predicate(t *testing.T, right uint32) *logic.Obligation {
	t.Helper()
	o, err := logic.New(logic.Spec{Width: strconv.IntSize, Inputs: []logic.Sort{logic.BV8, logic.BV8},
		Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.BV8}, {Op: logic.Arg, Sort: logic.BV8, Value: 1}, {Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, right}}}, Conclusion: 2})
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func TestCallerDependencies(t *testing.T) {
	s := callerSelection(t)
	opts := Options{CacheDir: t.TempDir(), Policy: engine.RequireNative, Budget: time.Minute, Session: new(Session)}
	run := func(want Decision, reused bool) Report {
		t.Helper()
		report, err := Verify(t.Context(), s, opts)
		if err != nil || report.Decision != want {
			t.Fatalf("decision %s: %v", report.Decision, err)
		}
		if len(report.Roots) != 2 || len(report.Manifest) != 2 || len(report.Claims) != 2 {
			t.Fatal("lost duplicate source or dependency")
		}
		root := report.Roots[0].Claim
		if root.ID() != report.Roots[1].Claim.ID() || root.ID() != report.Claims[0].ID || root.Spec().Dependencies[0] != report.Claims[1].ID {
			t.Fatal("bad closure")
		}
		for _, claim := range report.Claims {
			if len(claim.Origins) != 2 || claim.Origins[0] == claim.Origins[1] || len(claim.Evidence) != 1 {
				t.Fatal("missing occurrences or duplicated check")
			}
		}
		ev := report.Claims[0].Evidence[0]
		if report.AnalysisReused != reused || ev.Reused != reused || ev.Native == nil {
			t.Fatalf("caller: %+v", ev)
		}
		return report
	}
	cold := run(Checked, false)
	warm := run(Checked, true)
	for i, c := range warm.Claims {
		e := c.Evidence[0]
		if !e.Reused || e.RequestID == cold.Claims[i].Evidence[0].RequestID {
			t.Fatal("expected fresh check of reused artifact")
		}
	}
	// The caller identity is still true. Changing Add's precondition from
	// x == x to x == y invalidates both IDs and adds a failing obligation.
	s.Contracts[0].Predicate = predicate(t, 1)
	changed := run(Unresolved, false)
	for i, c := range changed.Claims {
		if c.ID == warm.Claims[i].ID {
			t.Fatal("stale caller or precondition")
		}
	}
	repeated := run(Unresolved, true)
	dep := repeated.Claims[1].Evidence[0]
	if dep.Status != engine.Witness || dep.Witness == nil || dep.Reused {
		t.Fatal("witness credited or lost")
	}
	// A well-framed cache entry with the wrong certificate cannot be
	// ignored even when the caller's own check succeeds.
	s.Contracts[0].Predicate = predicate(t, 0)
	bad, err := loadArtifact(opts.CacheDir, warm.Roots[0].Claim, native.Format)
	if err != nil || bad == nil {
		t.Fatal(err)
	}
	if err := saveArtifact(opts.CacheDir, s.Contracts[0].Predicate, *bad); err != nil {
		t.Fatal(err)
	}
	if got, err := Verify(t.Context(), s, opts); !errors.Is(err, ErrInvalid) || got.Decision != Invalid {
		t.Fatalf("corrupt dependency: %s %v", got.Decision, err)
	}
}

func TestSourceChangeDuringVerification(t *testing.T) {
	s := callerSelection(t)
	p, err := condition.Generate(s.Dir, s.Run, s.Contracts, s.Patterns...)
	if err != nil {
		t.Fatal(err)
	}
	// Simulate a source edit after discovery but before reporting.
	if err := os.WriteFile(filepath.Join(s.Dir, "added_test.go"), []byte("package caller\nfunc RuleAdded(x bool) bool {return x}"), 0600); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), time.Minute)
	defer cancel()
	out := Report{Decision: Unresolved}
	err = checkPlan(ctx, s, Options{Policy: engine.RequireNative}, p, []engine.Kind{engine.Native}, &out)
	if !errors.Is(err, ErrInvalid) || out.Decision == Checked {
		t.Fatal("accepted stale selection", err)
	}
}

func TestInvalidDispatch(t *testing.T) {
	opts := Options{Budget: time.Minute}
	if r, err := Verify(t.Context(), Selection{}, opts); r.Decision != Invalid || !errors.Is(err, ErrInvalid) {
		t.Fatal(r, err)
	}
	opts.Policy = engine.RequireReplay
	if r, err := Verify(t.Context(), Selection{}, opts); r.Decision != Unresolved || err == nil {
		t.Fatal(r, err)
	}
	opts.Policy = engine.RequireNative
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if r, err := Verify(ctx, Selection{}, opts); r.Decision != Unresolved || !errors.Is(err, context.Canceled) {
		t.Fatal(r, err)
	}
	opts.Budget = 0
	if r, err := Verify(t.Context(), Selection{}, opts); r.Decision != Unresolved || !errors.Is(err, context.DeadlineExceeded) {
		t.Fatal(r, err)
	}
}

// Follow the same caller and its dependency through successive policy
// changes. An independent Lean proof cannot stand in for native replay.
func TestPlanPolicies(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("requires Lean 4.22.0")
	}
	s := callerSelection(t)
	adapter, err := leanengine.New(t.Context(), leanengine.Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer adapter.Close()
	opts := Options{CacheDir: t.TempDir(), Lean: adapter, Budget: 2 * time.Minute, Session: new(Session)}
	for _, policy := range []engine.Policy{engine.RequireNative, engine.RequireBoth, engine.RequireReplay, engine.RequireLean} {
		opts.Policy = policy
		r, err := Verify(t.Context(), s, opts)
		if err != nil || r.Decision != Checked || len(r.Claims) != 2 || r.AnalysisReused != (policy != engine.RequireNative) {
			t.Fatalf("%s: %s %v", policy, r.Decision, err)
		}
		for _, c := range r.Claims {
			e := c.Evidence
			switch policy {
			case engine.RequireNative:
				if len(e) != 1 || e[0].Reused || e[0].Native == nil {
					t.Fatal(policy, e)
				}
			case engine.RequireBoth:
				if len(e) != 2 || !e[0].Reused || e[0].Native == nil || e[1].Reused || e[1].Lean == nil {
					t.Fatal(policy, e)
				}
			case engine.RequireReplay:
				if len(e) != 1 || !e[0].Reused || e[0].Replay == nil || e[0].Lean != nil {
					t.Fatal(policy, e)
				}
			case engine.RequireLean:
				if len(e) != 1 || !e[0].Reused || e[0].Lean == nil {
					t.Fatal(policy, e)
				}
			}
		}
	}
}
