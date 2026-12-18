package conform

import (
	"errors"
	"os/exec"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const choices = `def admit (xs : List String) : Bool := xs == ["1"]

def accepts (xs : List String) (status : String) (ys state : List String) : Bool :=
  xs == ["1"] && status == "returned" && (ys == ["2"] || ys == ["3"]) && state == ["true"]
`

func TestOracleRelation(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	p := Plan{
		Inputs:    []Field{{"input[0]", "uint8", 8, false}},
		Results:   []Field{{"result[0]", "uint8", 8, false}},
		PostState: []Field{{"postState[0].B", "bool", 1, false}},
	}
	b, err := GenerateAdmitted(t.Context(), p, GenerateOptions{Samples: 3, Seed: 42}, choices)
	if err != nil || b.Attempts != 4 || b.Discarded["oracle"] != 1 {
		t.Fatal(b, err)
	}
	mk := func(i int, value string) Observation {
		return Observation{Version: Version, ID: b.Cases[i].ID, Status: core.Returned, Results: []string{value}, PostState: []string{"true"}}
	}
	lean := []Observation{mk(0, "2"), mk(1, "2"), mk(2, "4")}
	native := []Observation{mk(1, "4"), mk(0, "3"), mk(2, "4")}
	c, err := p.Compare(b.Cases, lean, native)
	if err != nil || c.Mismatched != 2 {
		t.Fatal(c, err)
	}
	// Both outputs of the first case are legal. The second violates only on
	// Go. Both backends agree on the third and both violate the relation.
	o, err := p.CheckOracle(t.Context(), choices, b.Cases, lean, native)
	if err != nil || o.Checked != 3 || o.GoViolations != 2 || o.LeanViolations != 1 || o.SharedViolations != 1 || o.FirstBackend != "go" || o.First.Case.ID != b.Cases[1].ID {
		t.Fatal(o, err)
	}
	b, err = GenerateAdmitted(t.Context(), p, GenerateOptions{Samples: 1, MaxAttempts: 1}, choices)
	if !errors.Is(err, ErrAttempts) || b.Discarded["oracle"] != 1 || len(b.Cases) != 0 {
		t.Fatal(err, b)
	}
}
