package modpilot

import (
	"context"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

func TestTryDirectCallerWitnesses(t *testing.T) {
	const base = "../modcontract/testdata/"
	req := Request{Action: "try", Dir: ".", Scope: mc.Selection{Patterns: []string{base + "client", base + "mutants", base + "quota"}}}
	plan, err := condition.Callers(t.Context(), req.Dir, req.Scope)
	if err != nil {
		t.Fatal(err)
	}
	var r Report
	tryCallers(t.Context(), req, plan, &r)
	if r.State != "violation" || r.Callers.State != r.State || r.Success() || len(r.Violations) != 4 {
		t.Fatalf("%+v", r)
	}
	want := map[string][]uint64{"Available": {0, 1}, "Swapped": {1, 0}, "Reversed": {0, 1}, "Discard": {0, 1}}
	for _, v := range r.Violations {
		if !slices.Equal(v.Inputs, want[v.Site.Caller.Name]) || !slices.Equal(v.Arguments, []uint64{0, 1}) || v.Clause != "requires.1" {
			t.Fatalf("wrong witness %+v", v)
		}
		delete(want, v.Site.Caller.Name)
	}
	// A changed selection cannot confirm a candidate or retain earlier
	// violations even when the inputs falsify an old claim.
	req.Scope.Patterns = []string{"./missing"}
	tryCallers(t.Context(), req, plan, &r)
	if r.State != "unproved" || len(r.Violations) != 0 || !strings.Contains(r.Callers.Detail, "unresolved") {
		t.Fatal(r)
	}
}

func TestTryDirectCallerSampling(t *testing.T) {
	req := Request{Action: "try", Dir: ".", Scope: mc.Selection{Patterns: []string{"../modcontract/testdata/quota"}}}
	plan, err := condition.Callers(t.Context(), req.Dir, req.Scope)
	if err != nil {
		t.Fatal(err)
	}
	var r Report
	tryCallers(t.Context(), req, plan, &r)
	if r.State != "sampled" || r.Callers.State != "sampled" || r.Implementations.State != "" || !r.Success() {
		t.Fatal(r)
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	tryCallers(ctx, req, plan, &r)
	if r.Success() {
		t.Fatal("accepted cancelled sampling")
	}
	req.Action = "status"
	tryCallers(t.Context(), req, plan, &r)
	if r.Success() {
		t.Fatal("accepted non-try request")
	}
}

func TestProbeZeroInputs(t *testing.T) {
	bad, err := logic.New(logic.Spec{Width: 64, Nodes: []logic.Node{{Op: logic.Const, Sort: logic.Bool}}})
	if err != nil {
		t.Fatal(err)
	}
	if got, err := probeCaller(t.Context(), bad); err != nil || got == nil || len(got) != 0 {
		t.Fatalf("%v, %v", got, err)
	}
}
