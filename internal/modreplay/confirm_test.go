package modreplay

import (
	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"slices"
	"testing"
)

func TestConfirmViolation(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"../modcontract/testdata/client", "../modcontract/testdata/quota"}}
	p, err := condition.Callers(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	for i, r := range p.Roots {
		if r.Owner.Name != "Available" {
			continue
		}
		inputs := []uint64{0, 1}
		witness, err := Confirm(t.Context(), ".", sel, p, i, inputs)
		if err != nil || witness.Site != *r.Site || witness.Clause != r.Clause || !slices.Equal(witness.Arguments, inputs) {
			t.Fatalf("%+v: %v", witness, err)
		}
		if _, err := Confirm(t.Context(), ".", sel, p, i, []uint64{1, 0}); err == nil {
			t.Fatal("accepted valid input")
		}
		p.Roots[i].Clause = "substituted"
		if _, err := Confirm(t.Context(), ".", sel, p, i, inputs); err == nil {
			t.Fatal("accepted stale plan")
		}
		return
	}
	t.Fatal("missing Available")
}
