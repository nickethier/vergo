package modaudit

import (
	"os"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestAuditSummaries(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for checked Lean composition")
	}
	for _, path := range []string{quotaDir, "../condition/testdata/summary"} {
		t.Run(path, func(t *testing.T) {
			sel := mc.Selection{Patterns: []string{"."}}
			plan, err := condition.Summaries(t.Context(), path, sel)
			if err != nil {
				t.Fatal(err)
			}
			if len(plan.Bridges) == 0 {
				t.Fatal("no postcondition usage")
			}
			if err := AuditSummaries(t.Context(), path, sel, plan); err != nil {
				t.Fatal(err)
			}
			plan.Bridges = plan.Bridges[1:]
			if err := AuditSummaries(t.Context(), path, sel, plan); err == nil {
				t.Fatal("accepted missing bridge")
			}
		})
	}
}
