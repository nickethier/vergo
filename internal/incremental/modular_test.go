package incremental

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestModularPolicy(t *testing.T) {
	for _, policy := range []engine.Policy{engine.RequireNative, engine.RequireReplay, engine.RequireBoth, ""} {
		r, err := VerifyModular(t.Context(), ".", mc.Selection{}, Options{Policy: policy, Budget: time.Minute})
		if r.Decision != Invalid || !errors.Is(err, ErrInvalid) {
			t.Fatalf("policy %q: %s, %v", policy, r.Decision, err)
		}
	}
	r, err := VerifyModular(t.Context(), ".", mc.Selection{}, Options{Policy: engine.RequireLean, Budget: time.Minute})
	if r.Decision != Unresolved || err == nil {
		t.Fatalf("missing Lean adapter: %s, %v", r.Decision, err)
	}
}

const editsProd = `package edits
func Inc(x uint8)(r uint8) { return x+1 }
func Safe(x uint8) uint8 { if x<255 { return Inc(x) }; return x }
func Unused() uint8 { return 2 }
`

// Both tests load the same standalone module without a workspace fallback.
func editsModule(t *testing.T) (string, func(string, string)) {
	t.Helper()
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	write := func(file, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	root, err := filepath.Abs("../../pkg")
	if err != nil {
		t.Fatal(err)
	}
	write("go.mod", strings.TrimSpace(testutil.GoMod("example.org/edits"))+".0\n\nrequire github.com/nickethier/vergo/pkg v0.0.0\nreplace github.com/nickethier/vergo/pkg => "+fmt.Sprintf("%q", filepath.ToSlash(root))+"\n")

	const external = `package edits
import "github.com/nickethier/vergo/pkg/contract"
func ContractInc(c contract.C,x,r uint8) { c.Requires(x<255); c.Ensures(r==x+1) }
`
	write("edits.go", editsProd)
	write("edits_test.go", external)
	return dir, write
}

// Catch module resolution and stale caller plans even on builders without Lean.
// Regenerate the edited plan too so an import failure cannot pass for rejection.
func TestModularSourceEdits(t *testing.T) {
	dir, write := editsModule(t)
	sel := mc.Selection{Patterns: []string{"."}}
	impl, err := condition.Implementations(t.Context(), dir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(impl.Roots) != 3 {
		t.Fatalf("got %d implementation roots, want 3", len(impl.Roots))
	}
	before, err := condition.Callers(t.Context(), dir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(before.Roots) != 1 {
		t.Fatalf("got %d caller roots, want 1", len(before.Roots))
	}
	write("edits.go", editsProd+"func Bad() uint8 { return Inc(255) }\n")
	after, err := condition.Callers(t.Context(), dir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(after.Roots) != 2 {
		t.Fatalf("got %d caller roots after adding Bad, want 2", len(after.Roots))
	}
	if err := after.Validate(t.Context(), dir, sel); err != nil {
		t.Fatal(err)
	}
	if err := before.Validate(t.Context(), dir, sel); err == nil {
		t.Fatal("accepted a plan missing the new caller")
	}
	closure, err := logic.NewClosure(after.Entries)
	if err != nil {
		t.Fatal(err)
	}
	for _, root := range after.Roots {
		if root.Owner.Name == "Bad" {
			goal, _ := closure.Lookup(root.Claim)
			if goal == nil {
				t.Fatal("missing claim for Bad")
			}
			if ok, err := goal.Eval(nil); err != nil || ok {
				t.Fatalf("Inc(255) requires x < 255, got %v, %v", ok, err)
			}
			return
		}
	}
	t.Fatal("missing requirement for Bad")
}

// Compare independent searches and cached candidates under the same Lean
// policy. This checks experimental plan evidence only, never a receipt.
func TestModularEdits(t *testing.T) {
	if os.Getenv("VERGO_MC8") != "1" {
		t.Skip("set VERGO_MC8=1 for Lean 4.22.0")
	}
	adapter, err := leanengine.New(t.Context(), leanengine.Persistent)
	if err != nil {
		t.Fatal(err)
	}
	defer adapter.Close()
	dir, write := editsModule(t)
	const inline = `package edits
import "github.com/nickethier/vergo/pkg/contract"
func Inc(x uint8)(r uint8) {
	if contract.Spec { var c contract.C; c.Requires(x<255); c.Ensures(r==x+1) }
	return x+1
}
func Safe(x uint8) uint8 { if x<255 { return Inc(x) }; return x }
func Unused() uint8 { return 2 }
`

	cache := t.TempDir()
	sel := mc.Selection{Patterns: []string{"."}}
	opts := Options{Policy: engine.RequireLean, Lean: adapter, Budget: 2 * time.Minute, CacheDir: cache}
	seen := map[string]bool{}
	run := func(label string, decision Decision, reuse bool) ModularReport {
		t.Helper()
		var reports [2]ModularReport
		for i, store := range []string{"", cache} {
			o := opts
			o.CacheDir = store
			begin := time.Now()
			r, err := VerifyModular(t.Context(), dir, sel, o)
			elapsed := time.Since(begin)
			if err != nil || r.Decision != decision || r.Binding == ([32]byte{}) || r.Policy != opts.Policy || r.Implementation == nil || r.Callers == nil || len(r.Implementation.Roots) != 3 || len(r.Callers.Roots) != 1 || len(r.Claims) != 4 {
				t.Fatalf("%s cached=%t: decision=%s claims=%d err=%v", label, i == 1, r.Decision, len(r.Claims), err)
			}
			hits, checks := 0, 0
			for _, claim := range r.Claims {
				if len(claim.Evidence) != 1 || len(claim.Origins) == 0 {
					t.Fatalf("missing evidence or source: %+v", claim)
				}
				e := &claim.Evidence[0]
				if e.Kind != engine.Lean || e.Replay != nil || e.Native != nil || e.RequestID == "" || seen[e.RequestID] {
					t.Fatalf("unexpected or stale evidence: %+v", e)
				}
				seen[e.RequestID] = true
				if e.Reused {
					hits++
				}
				if e.Status == engine.Candidate {
					if e.Lean == nil || e.Lean.RequestID != e.RequestID || e.Lean.ObligationID != claim.ID || e.Lean.Stats.Audit == "" || e.Lean.Policy != opts.Policy {
						t.Fatalf("missing fresh audit: %+v", e)
					}
					checks++
					e.Lean.RequestID = ""
					e.Lean.Stats = leanengine.Stats{Audit: e.Lean.Stats.Audit}
				} else if e.Status != engine.Unknown || e.Reused || e.Lean != nil {
					t.Fatalf("unexpected unresolved evidence: %+v", e)
				}
				e.RequestID = ""
				e.Reused = false
			}
			t.Logf("%s cached=%t %s reused=%d checks=%d elapsed=%s", label, i == 1, r.Decision, hits, checks, elapsed)
			wantHits := 0
			if reuse && i == 1 {
				wantHits = len(r.Claims)
			}
			if hits != wantHits || (checks == len(r.Claims)) != (decision == Checked) {
				t.Fatalf("%s: reused=%d want=%d checks=%d", label, hits, wantHits, checks)
			}
			reports[i] = r
		}
		if !reflect.DeepEqual(reports[0], reports[1]) {
			t.Fatalf("%s: uncached and incremental plans or checked evidence differ", label)
		}
		return reports[1]
	}

	first := run("external", Checked, false)
	if err := os.Remove(filepath.Join(dir, "edits_test.go")); err != nil {
		t.Fatal(err)
	}
	write("edits.go", inline)
	moved := run("inline", Checked, false)
	if moved.Binding == first.Binding {
		t.Fatal("lost authoring provenance")
	}
	warm := run("warm", Checked, true)
	if warm.Binding != moved.Binding {
		t.Fatal("unstable binding")
	}
	sel.GOOS, sel.GOARCH = "linux", "386"
	if warm.Scope.GOARCH == "386" {
		sel.GOARCH = "amd64"
	}
	if r := run("target", Checked, false); r.Binding == warm.Binding || r.Roots[0].Claim.Spec().Width == warm.Roots[0].Claim.Spec().Width {
		t.Fatal("stale target width")
	}
	sel.GOOS, sel.GOARCH = "", ""
	write("edits.go", strings.Replace(inline, "return 2", "return 3", 1))
	if r := run("unrelated", Checked, true); r.Binding != warm.Binding {
		t.Fatal("unrelated edit discarded checked candidates")
	}
	write("edits.go", strings.Replace(inline, "return x+1", "return x-1", 1))
	if r := run("callee", Unresolved, false); r.Binding == warm.Binding {
		t.Fatal("stale implementation")
	}
	write("edits.go", strings.Replace(inline, "x<255", "x<254", 1))
	if r := run("predicate", Unresolved, false); r.Binding == warm.Binding {
		t.Fatal("stale precondition")
	}
	write("edits.go", editsProd)
	if r, err := VerifyModular(t.Context(), dir, sel, opts); err == nil || r.Decision != Unresolved {
		t.Fatalf("declaration removed: %s %v", r.Decision, err)
	}
	write("edits.go", inline)
	// Reframe forged bytes under the right digest. Only the fresh Lean
	// checker can reject this well-formed but incorrect candidate.
	cachePath := filepath.Join(cache, fmt.Sprintf("modular-v1-%x", warm.Binding))
	goal := warm.Callers.Entries[0].Claim
	if err := saveArtifact(cachePath, goal, engine.Artifact{Format: leanengine.Format, Bytes: []byte("forged")}); err != nil {
		t.Fatal(err)
	}
	if r, err := VerifyModular(t.Context(), dir, sel, opts); r.Decision != Invalid || !errors.Is(err, ErrInvalid) {
		t.Fatalf("corrupt caller candidate: %s %v", r.Decision, err)
	}
}
