package main

import (
	"encoding/json"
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
