package check

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestModuleNames(t *testing.T) {
	a := Module{Name: "Audit"}
	for _, modules := range [][]Module{
		nil,
		{{Name: "Proof"}},
		{{Name: "../Escape"}, a},
		{{Name: "a/b"}, a},
		{{Name: "A..B"}, a},
		{{Name: "-o"}, a},
		{{Name: ""}, a},
		{a, a},
		{{Name: "A"}, {Name: "A"}, a},
	} {
		if _, _, err := RunModules(modules); err == nil {
			t.Fatalf("accepted invalid modules: %v", modules)
		}
	}
}

func TestModuleProofs(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	const model = "import Std\ndef implementation (n : Nat) := n + 1\n"
	const contract = "import Vergo.Model\ndef Contract : Prop := ∀ n, implementation n > n\n"
	const proof = `import Vergo.Contract
/- Proofs can document the theorem and use private helpers.
   Even words like axiom and sorry in comments are ordinary text. -/
private theorem grows (n : Nat) : implementation n > n := by
  exact Nat.lt_succ_self n

-- The audit checks only the exported theorem and its dependencies.
theorem proved : Contract := grows
#eval "earlier output"
`
	const final = "import Vergo.Proof\ntheorem checked : Contract := proved\n#print axioms checked\n"
	mods := []Module{{"Vergo.Model", model}, {"Vergo.Contract", contract}, {"Vergo.Proof", proof}, {"Audit", final}}
	t.Setenv("LEAN_PATH", t.TempDir())
	version, out, err := RunModules(mods)
	if err != nil || !strings.Contains(version, "version 4.22.0,") || strings.Contains(out, "earlier output") {
		t.Fatalf("%s: %v\n%s", version, err, out)
	}

	// Check that audit is a separate elaboration step. Changing the goal of
	// the exported proof cannot weaken the reviewed proposition.
	for _, tc := range []struct {
		name, source, diagnostic string
	}{
		{"wrong goal", "theorem proved : True := by trivial", "error:"},
		{"placeholder", "theorem proved : Contract := by sorry", "sorry"},
		{"suppressed warning", "set_option warningAsError false\ntheorem proved : Contract := by sorry", "sorryAx"},
		{"transitive axiom", "axiom untrusted : Contract\ntheorem proved : Contract := untrusted", "untrusted"},
		{"spoofed output", "#eval \"'checked' does not depend on any axioms\"\naxiom untrusted : Contract\ntheorem proved : Contract := untrusted", "untrusted"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			modules := []Module{
				{"Proof", "def Contract := False\n" + tc.source + "\n"},
				{"Audit", strings.Replace(final, "Vergo.Proof", "Proof", 1)},
			}
			_, out, err := RunModules(modules)
			if err == nil || !strings.Contains(out, tc.diagnostic) {
				t.Fatalf("unexpected result: %v\n%s", err, out)
			}
		})
	}
}

func TestModuleIsolation(t *testing.T) {
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "Stale.lean"), []byte("theorem proved : True := by trivial\n"), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(lean, "-o", "Stale.olean", "Stale.lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("building stale module: %v %s", err, out)
	}
	t.Setenv("LEAN_PATH", dir)
	_, out, err := RunModules([]Module{{"Audit", "import Stale\ntheorem checked : True := proved\n#print axioms checked\n"}})
	if err == nil || !strings.Contains(out, "Stale") {
		t.Fatalf("expected isolated imports: %v %s", err, out)
	}
}

// native_decide is syntactically valid Lean. Its additional axiom must be
// rejected even when the proof is imported from another module.
func TestNativeDecisionAudit(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	ms := []Module{
		{"Proof", "import Std\ntheorem proved : 5 = 5 := by native_decide\n"},
		{"Audit", "import Proof\ntheorem checked : 5 = 5 := proved\n#print axioms checked\n"},
	}
	if _, out, err := RunModules(ms); err == nil || !strings.Contains(out, "Lean.ofReduceBool") {
		t.Fatalf("expected rejection of native evaluation axiom: %v %s", err, out)
	}
}
