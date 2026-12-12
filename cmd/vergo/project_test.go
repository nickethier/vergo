package main

import (
	"os/exec"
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
			ms, err := project(testModel, testContract, tc.parent, "Child", testContract, tc.helper, tc.validate)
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

func TestProjectPartialEmit(t *testing.T) {
	for _, tc := range []struct{ ns, contract, helperContract, helperProof, last string }{
		{"", "", "", "", "Model"},
		{"Child", testContract, testContract, "", "Contract"},
		{"Child", testContract, testContract, testHelperProof, "HelperProof"},
	} {
		ms, err := project(testModel, tc.contract, "", tc.ns, tc.helperContract, tc.helperProof, false)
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
	if _, err := project(testModel, testContract, testParentProof, "Child", testContract, "", false); err == nil {
		t.Fatal("missing helper proof accepted")
	}
	if _, err := project(testModel, testContract, testParentProof, "", "", testHelperProof, false); err == nil {
		t.Fatal("unused helper proof accepted")
	}
}

func TestProjectRequiresHelperContract(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// The parent proof does not depend on Child.proved. Audit must still
	// require its type to be the approved Child.Contract.
	ms, err := project(testModel, testContract, "intro n; exact Nat.lt_succ_self n", "Child", testContract,
		"import Contract\ntheorem proved : True := by trivial\n", false)
	if err != nil {
		t.Fatal(err)
	}
	if _, out, err := check.RunModules(ms); err == nil || !strings.Contains(out, "Audit.lean") {
		t.Fatalf("expected rejected helper goal: %v %s", err, out)
	}
}
