package core

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

// Quantify over both exits of a real unwind model, including a zero panic
// payload. Agreement covers the quoted program as well as the executable.
func TestExecutionProjections(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOWORK", "off")
	p, err := Load("../../testdata/conformance/m22_unwind", ".", "Cleanup")
	if err != nil {
		t.Fatal(err)
	}
	model, err := Render(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(model, panicSupport) {
		model += "\n" + panicSupport
	}
	if !strings.Contains(model, executionLean) {
		model += "\n" + executionLean
	}
	const audit = `
open Vergo

def cleanupExit (before code : Nat) (fail : Bool) : Execution Nat Nat :=
  let after := ((code * 2) % 2^64 + before) % 2^64
  if fail then .panicked .explicitPanic (some code) (some after)
  else .returned code (some after)

example : (Execution.panicked .explicitPanic none (some 5) : Execution Nat Nat).toTuple = none := rfl
example : (Execution.panicked .explicitPanic (some 0) none : Execution Nat Nat).toTuple = none := rfl
example : (Execution.exhausted : Execution Nat Nat).toTagged = none := rfl
example : (Execution.rejected : Execution Nat Nat).toTagged = none := rfl

theorem checked : Agreement ∧ ∀ before code fail,
    let r := cleanupExit before code fail
    r.toTuple = some (implementation before code fail) ∧
    r.toOption = (if fail then none else some code) ∧
    r.toTagged = some (if fail then .panic else .done code) := by
  refine ⟨validated, ?_⟩
  intro before code fail
  cases fail <;> exact ⟨rfl, rfl, rfl⟩
#print axioms checked
`
	if _, out, err := check.Run(model + audit); err != nil {
		t.Fatalf("%v %.1500s", err, out)
	}
}
