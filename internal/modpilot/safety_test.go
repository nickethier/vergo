package modpilot

import (
	mc "github.com/nickethier/vergo/internal/modcontract"
	"testing"
)

func TestOperationInventory(t *testing.T) {
	r := Run(t.Context(), Request{Action: "status", Dir: ".", Safety: true, Scope: mc.Selection{Patterns: []string{"../condition/testdata/safety"}}})
	if !r.Success() || len(r.Operations) != 8 || r.Implementations.State != "unchecked" || r.Callers.State != "unchecked" {
		t.Fatal(r)
	}
	for _, o := range r.Operations {
		if len(o.Inputs) == 0 || o.Claim == "" {
			t.Fatal(o)
		}
	}
}
