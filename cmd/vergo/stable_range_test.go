package main

import (
	"encoding/json"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestMapOrderEvidence(t *testing.T) {
	p, err := core.Load("../../testdata/conformance/m43_range", ".", "Sum")
	if err != nil {
		t.Fatal(err)
	}
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.MapOrder {
		t.Fatalf("order interface: %v", err)
	}
	if err := validateRecordedReceiverDomain(p, abi); err != nil {
		t.Fatal(err)
	}
	stale := abi
	stale.MapOrder = false
	if validateRecordedReceiverDomain(p, stale) == nil {
		t.Fatal("accepted missing order witness in recorded domain")
	}
	plan := renderedInterfaces{Functions: []core.RenderInterface{abi}}
	rules := core.ModelAssumptions([]*core.Program{p})
	if _, err := renderingDigest(plan, rules, "ir", "model"); err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(engineResult{ModelAssumptions: rules})
	if err != nil {
		t.Fatal(err)
	}
	summary := verificationSummary(verificationReport{Checks: []verificationCheck{{Report: data}}}, false)
	if !strings.Contains(summary, core.MapOrderAssumption) {
		t.Fatal(summary)
	}
	for _, bad := range []map[string]string{nil, {core.MapOrderKey: "fixed"}} {
		if _, err := renderingDigest(plan, bad, "ir", "model"); err == nil {
			t.Fatal("accepted missing or altered order assumption")
		}
	}
	abi.Binders[len(abi.Binders)-1].Padding = true
	if _, err := renderingDigest(plan, rules, "ir", "model"); err == nil {
		t.Fatal("accepted padding in place of order")
	}
}

// Independent traversals record their count and key domain. A receipt
// cannot drop a witness, reorder the domain or relabel a witness as input.
func TestMapOrdersEvidence(t *testing.T) {
	p, err := core.Load("../../testdata/conformance/m43_range", ".", "Twice")
	if err != nil {
		t.Fatal(err)
	}
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.MapOrder || abi.MapTraversals != 2 || abi.MapKeys != 3 {
		t.Fatalf("order interface: %+v %v", abi, err)
	}
	if first, ok := abi.OrderWitnesses(); !ok || first != 0 || len(abi.Binders) != 2 {
		t.Fatalf("witness binders: %+v", abi.Binders)
	}
	if err := validateRecordedReceiverDomain(p, abi); err != nil {
		t.Fatal(err)
	}
	rules := core.ModelAssumptions([]*core.Program{p})
	if rules[core.MapOrdersKey] != core.MapOrdersAssumption || rules[core.MapOrderKey] != "" {
		t.Fatalf("assumptions: %v", rules)
	}
	plan := renderedInterfaces{Functions: []core.RenderInterface{abi}}
	if _, err := renderingDigest(plan, rules, "ir", "model"); err != nil {
		t.Fatal(err)
	}
	legacy := map[string]string{core.MapOrderKey: core.MapOrderAssumption}
	if _, err := renderingDigest(plan, legacy, "ir", "model"); err == nil {
		t.Fatal("accepted the single Boolean witness assumption")
	}
	for name, mutate := range map[string]func(*core.RenderInterface){
		"missing traversal": func(r *core.RenderInterface) { r.MapTraversals = 1 },
		"key count":         func(r *core.RenderInterface) { r.MapKeys = 2 },
		"padding":           func(r *core.RenderInterface) { r.Binders[1].Padding = true },
		"caller input":      func(r *core.RenderInterface) { r.Binders[0].Value.GoType = "bool" },
	} {
		stale := abi
		stale.Binders = slices.Clone(abi.Binders)
		mutate(&stale)
		if validateRecordedReceiverDomain(p, stale) == nil {
			if _, err := renderingDigest(renderedInterfaces{Functions: []core.RenderInterface{stale}}, rules, "ir", "model"); err == nil {
				t.Errorf("accepted %s", name)
			}
		}
	}
	goal, err := returnCoverage(abi, "model")
	if err != nil || !slices.Equal(goal.Choices, []string{"(order0 : Nat)", "(order1 : Nat)"}) || len(goal.Inputs) != 0 {
		t.Fatalf("coverage: %+v %v", goal, err)
	}
}
