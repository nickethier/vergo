package modaudit

import (
	"context"
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

const quotaDir = "../modcontract/testdata/quota"

func TestAuditModularRejectsStale(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"."}}
	plan, err := condition.Implementations(t.Context(), quotaDir, sel)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if err := AuditModular(ctx, quotaDir, sel, plan); !errors.Is(err, context.Canceled) {
		t.Fatalf("cancelled audit: %v", err)
	}
	plan.Entries = plan.Entries[:len(plan.Entries)-1]
	if err := AuditModular(t.Context(), quotaDir, sel, plan); err == nil || !strings.Contains(err.Error(), "differs") {
		t.Fatalf("incomplete plan: %v", err)
	}
}

func TestAuditModularQuota(t *testing.T) {
	if os.Getenv("VERGO_L3") == "" {
		t.Skip("set VERGO_L3=1 for Lean 4.22.0")
	}
	sel := mc.Selection{Patterns: []string{"."}}
	plan, err := condition.Implementations(t.Context(), quotaDir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if err := AuditModular(t.Context(), quotaDir, sel, plan); err != nil {
		t.Fatal(err)
	}
}

func TestAuditModularDependencies(t *testing.T) {
	goal := func(site string, value uint64, deps ...logic.ID) logic.Located {
		claim, err := logic.New(logic.Spec{Width: 64, Nodes: []logic.Node{{Op: logic.Const, Sort: logic.Bool, Value: value}}, Dependencies: deps})
		if err != nil {
			t.Fatal(err)
		}
		return logic.Located{Claim: claim, Origin: logic.Origin{Program: "example", Site: site}}
	}
	bad := goal("false-dependency", 0)
	root := goal("true-root", 1, bad.Claim.ID())
	if err := auditEntries(t.Context(), []logic.Located{root}); err == nil || !strings.Contains(err.Error(), "dependency") {
		t.Fatalf("missing dependency: %v", err)
	}
	if os.Getenv("VERGO_L3") != "" {
		if err := auditEntries(t.Context(), []logic.Located{bad, root}); err == nil || !strings.Contains(err.Error(), "false-dependency: Lean unknown") {
			t.Fatalf("false dependency: %v", err)
		}
	}
}
