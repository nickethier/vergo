package modaudit

import (
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestAuditCallersRejectsChanges(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"."}}
	plan, err := condition.Callers(t.Context(), quotaDir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if len(plan.Entries) == 0 || len(plan.Inventory.Sites) == 0 {
		t.Fatal("empty quota plan")
	}
	incomplete := *plan
	incomplete.Entries = incomplete.Entries[:len(incomplete.Entries)-1]
	if err := AuditCallers(t.Context(), quotaDir, sel, &incomplete); err == nil || !strings.Contains(err.Error(), "differs") {
		t.Fatalf("incomplete plan: %v", err)
	}
	plan.Inventory.Sites[0].Path = "stale"
	if err := AuditCallers(t.Context(), quotaDir, sel, plan); err == nil || !strings.Contains(err.Error(), "differs") {
		t.Fatalf("stale site: %v", err)
	}
}

func TestAuditCallersQuota(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean 4.22.0")
	}
	sel := mc.Selection{Patterns: []string{"."}}
	plan, err := condition.Callers(t.Context(), quotaDir, sel)
	if err != nil {
		t.Fatal(err)
	}
	sites := map[int]bool{}
	for _, root := range plan.Roots {
		if root.Kind == mc.Caller && root.Site != nil && root.Site.Caller.Name == "Allocate" {
			sites[root.Site.Ordinal] = true
		}
	}
	if !sites[0] || !sites[1] {
		t.Fatalf("missing Allocate proofs: %+v", plan.Roots)
	}
	if err := AuditCallers(t.Context(), quotaDir, sel, plan); err != nil {
		t.Fatal(err)
	}
}
