package modaudit

import (
	"os"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestAuditSafety(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"../condition/testdata/divsafe"}}
	p, err := condition.Safety(t.Context(), ".", sel)
	if err != nil || len(p.Sites) != 2 {
		t.Fatalf("%+v %v", p, err)
	}
	if os.Getenv("VERGO_L3") != "" {
		if err := AuditSafety(t.Context(), ".", sel, p); err != nil {
			t.Fatal(err)
		}
	}
	p.Sites = p.Sites[:1]
	if err := AuditSafety(t.Context(), ".", sel, p); err == nil {
		t.Fatal("accepted a dropped operation")
	}
}
