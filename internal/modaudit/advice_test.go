package modaudit

import (
	mc "github.com/nickethier/vergo/internal/modcontract"
	"os"
	"testing"
)

func TestAuditSuggestions(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean")
	}
	for _, fixture := range []string{"views", "safety"} {
		sel := mc.Selection{Patterns: []string{"../condition/testdata/" + fixture}}
		if err := AuditSuggestions(t.Context(), ".", sel); err != nil {
			t.Fatalf("%s: %v", fixture, err)
		}
	}
}
