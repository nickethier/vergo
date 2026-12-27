package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

const testModel = `import Std
namespace Child
def implementation (n : Nat) := n + 1
def Agreement : Prop := ∀ n, implementation n = n + 1
theorem validated : Agreement := by intro n; rfl
end Child
def implementation (n : Nat) := Child.implementation n
def Agreement : Prop := ∀ n, implementation n = Child.implementation n
theorem validated : Agreement := by intro n; rfl
`
const testContract = `import Model
def Contract : Prop := ∀ n, implementation n > n
`
const testHelperProof = `/- Example header /- nested comment -/
import Nonexistent
-/
import Contract

/- A private theorem in the helper namespace.
   Comments can mention commands like #check or sorry. -/
private theorem successor (n : Nat) : implementation n > n := by
  exact Nat.lt_succ_self n

theorem proved : Contract := successor
`
const testParentProof = `-- A complete Lean proof with its own auxiliary theorem.
import Contract
private theorem viaChild (n : Nat) : implementation n > n := by
  exact Child.proved n

/-- The reviewed contract stays outside this module. -/
theorem proved : Contract := viaChild
`

func TestProjectModules(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct {
		name, parent, helper string
		validate             bool
	}{
		{"files", testParentProof, testHelperProof, false},
		{"fragments", "intro n\nexact Child.proved n", "intro n\nexact Nat.lt_succ_self n", false},
		{"validate", "", "", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ms, err := project(64, testModel, testContract, tc.parent, []helperModule{{"Child", testContract, tc.helper}}, tc.validate)
			if err != nil {
				t.Fatal(err)
			}
			if _, out, err := check.RunModules(ms); err != nil {
				t.Fatalf("%v\n%s", err, out)
			}
			source := flatten(ms)
			if strings.Contains(source, "import Child") || strings.Contains(source, "import Model") || strings.Contains(source, "import Contract") || strings.Contains(source, "import Proof") || strings.Contains(source, "import HelperProof") {
				t.Fatalf("flatten preserved local imports: %s", source)
			}
			if tc.validate && strings.Contains(source, "Contract") {
				t.Fatal("translation validation depended on a contract")
			}
			if _, out, err := check.Run(source); err != nil {
				t.Fatalf("%v\n%s\n%s", err, out, source)
			}
		})
	}
}

func TestProjectHelperDAG(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	model := strings.Replace(testModel, "namespace Child\n", `namespace Child
namespace Leaf
abbrev implementation (n : Nat) := n + 1
abbrev Agreement : Prop := True
theorem validated : Agreement := trivial
end Leaf
`, 1) + `
namespace Leaf
abbrev implementation (n : Nat) := n + 1
abbrev Agreement : Prop := True
theorem validated : Agreement := trivial
end Leaf
`
	leaf := "import Model\nimport Heap\n" + testContract
	parent := "import Model\nimport Partition\n" + testContract
	ms, err := project(64, model, testContract, testParentProof, []helperModule{
		{"Child", parent, "intro n\nexact Leaf.proved n"},
		{"Child.Leaf", leaf, testHelperProof},
		{"Leaf", leaf, testHelperProof},
	}, false)
	if err != nil {
		t.Fatal(err)
	}
	order := map[string]int{}
	for i, m := range ms {
		order[m.Name] = i + 1
		if m.Name == "Contract" {
			for _, line := range []string{"import Model\n", "import Heap\n", "import Partition\n"} {
				if strings.Count(m.Source, line) != 1 {
					t.Fatalf("expected one %q: %s", line, m.Source)
				}
			}
		}
	}
	if order["Partition"] == 0 || order["Partition"] >= order["Heap"] || order["Heap"] >= order["Contract"] ||
		order["HelperProof1"] == 0 || order["HelperProof1"] >= order["HelperProof"] {
		t.Fatalf("unexpected module order: %v", order)
	}
	if _, out, err := check.RunModules(ms); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	if _, out, err := check.Run(flatten(ms)); err != nil {
		t.Fatalf("flatten: %v\n%s", err, out)
	}
}

func TestProjectNamedHelperProofs(t *testing.T) {
	deps := []dependency{{kind: "heap-sort"}, {kind: "less"}, {kind: "less"}}
	for _, tc := range []struct {
		flags, want []string
	}{
		{[]string{"less=a=b.proof", "heap-sort=heap.proof"}, []string{"heap.proof", "a=b.proof", "a=b.proof"}},
		{[]string{"heap.proof", "a=b.proof", "other.proof"}, []string{"heap.proof", "a=b.proof", "other.proof"}},
		{[]string{"less=l.proof"}, nil},
		{[]string{"less=l.proof", "unknown=x.proof"}, nil},
		{[]string{"less=l.proof", "heap.proof"}, nil},
		{[]string{"less=l.proof", "less=other.proof", "heap-sort=h.proof"}, nil},
	} {
		got, err := helperProofPaths(tc.flags, deps)
		if (err != nil) != (tc.want == nil) || !slices.Equal(got, tc.want) {
			t.Errorf("%v: got %v, %v, want %v", tc.flags, got, err, tc.want)
		}
	}
}

func TestProjectSupportDiamond(t *testing.T) {
	ms := appendSupportModules(nil, "import Heap\nimport Ordinary\nimport Partition\nimport PartialStep\nimport InsertionStep\nimport InsertionFuel\nimport BitsLen\nimport BitsLen\n")
	var names []string
	for _, m := range ms {
		names = append(names, m.Name)
	}
	want := []string{"Partition", "Heap", "Ordinary", "InsertionStep", "PartialStep", "InsertionFuel", "BitsLen"}
	if !slices.Equal(names, want) {
		t.Fatalf("support DAG order: got %v, want %v", names, want)
	}
}

// A proof about Go's own search code uses the definitions that Vergo trusts for
// the assembly, not a copy of them.
func TestProjectTrustedModules(t *testing.T) {
	for name, file := range map[string]string{"Search": "Search.lean", "TextSearch": "TextSearch.lean", "FloatArith": "FloatArith.lean"} {
		want, err := os.ReadFile(filepath.Join("..", "..", "internal", "core", file))
		if err != nil {
			t.Fatal(err)
		}
		ms := appendSupportModules(nil, "import Model\nimport "+name+"\n")
		if len(ms) != 1 || ms[0].Name != name || strings.TrimPrefix(ms[0].Source, "import Model\n") != string(want) {
			t.Errorf("import %s: got %d modules", name, len(ms))
		}
	}
}

func TestProjectPartialEmit(t *testing.T) {
	for _, tc := range []struct{ ns, contract, helperContract, helperProof, last string }{
		{"", "", "", "", "Model"},
		{"Child", testContract, testContract, "", "Contract"},
		{"Child", testContract, testContract, testHelperProof, "HelperProof"},
	} {
		var helpers []helperModule
		if tc.ns != "" {
			helpers = []helperModule{{tc.ns, tc.helperContract, tc.helperProof}}
		}
		ms, err := project(64, testModel, tc.contract, "", helpers, false)
		if err != nil {
			t.Fatal(err)
		}
		if ms[len(ms)-1].Name != tc.last {
			t.Fatalf("unexpected last module %s", ms[len(ms)-1].Name)
		}
		if _, _, err := check.RunModules(ms); err == nil {
			t.Fatal("accepted incomplete emit as an audited check")
		}
	}
	if _, err := project(64, testModel, testContract, testParentProof, []helperModule{{"Child", testContract, ""}}, false); err == nil {
		t.Fatal("missing helper proof accepted")
	}
	if _, err := project(64, testModel, testContract, testParentProof, []helperModule{{"", "", testHelperProof}}, false); err == nil {
		t.Fatal("unused helper proof accepted")
	}
}

func TestProjectRequiresHelperContract(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// The parent proof does not depend on Child.proved. Audit must still
	// require its type to be the approved Child.Contract.
	ms, err := project(64, testModel, testContract, "intro n; exact Nat.lt_succ_self n", []helperModule{{"Child", testContract,
		"import Contract\ntheorem proved : True := by trivial\n"}}, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, err := check.RunModules(ms); err == nil || !strings.Contains(out, "Audit.lean") {
		t.Fatalf("expected rejected helper goal: %v %s", err, out)
	}
}

func TestDeclarationIsolation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// Reuse the same name in the model, contract and proof. Each theorem
	// refers to its own declaration, including after single-file export.
	model := testModel + "\ndef step : Nat := 1\n"
	contract := "import Model\ndef step : Nat := 2\ndef Contract : Prop := step = 2 ∧ _root_.step = 1\n"
	proof := `import Contract
def step : Nat := 3
example : step = 3 := rfl
theorem proved : Contract.Contract := ⟨rfl, rfl⟩
`
	ms, err := project(64, model, contract, proof, nil, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, err := check.RunModules(ms); err != nil {
		t.Fatalf("%v %s", err, out)
	}
	if _, out, err := check.Run(flatten(ms)); err != nil {
		t.Fatalf("%v %s", err, out)
	}
	// A proof-local proposition cannot change the verifier's goal.
	shadow := "import Contract\ndef Contract : Prop := True\ntheorem proved : Proof.Contract := trivial\n"
	ms, err = project(64, model, "import Model\ndef Contract : Prop := False\n", shadow, nil, false)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, err := check.RunModules(ms); err == nil || !strings.Contains(out, "Audit.lean") {
		t.Fatalf("expected rejection in Audit: %v %s", err, out)
	}
}

func TestTargetModule(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// Use a deliberately unrelated model limit. The same contract must
	// resolve both boundary expressions from Target alone.
	const model = testModel + "\ndef indexLimit : Nat := 7\n"
	const contract = `import Model
import Target
def Contract : Prop := Target.maxInt + 1 = Target.intLimit ∧ indexLimit = 7
`
	for _, tc := range []struct {
		bits  int
		proof string
	}{
		{32, "example : Target.intLimit = 2^31 ∧ Target.maxInt = 2147483647 := by decide"},
		{64, "example : Target.intLimit = 2^63 ∧ Target.maxInt = 9223372036854775807 := by decide"},
	} {
		ms, err := project(tc.bits, model, contract, "import Contract\n"+tc.proof+"\ntheorem proved : Contract := by unfold Contract; decide\n", nil, false)
		if err != nil {
			t.Fatal(err)
		}
		if _, out, err := check.RunModules(ms); err != nil {
			t.Fatalf("%d: %v %s", tc.bits, err, out)
		}
	}
}
