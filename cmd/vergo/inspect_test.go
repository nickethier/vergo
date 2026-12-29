package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/conformance"
)

func TestInspectMBT(t *testing.T) {
	root := newMultiEngineModule(t)
	t.Setenv("VERGO_QUINT_BIN", "must-not-run")
	t.Setenv("VERGO_REQUIRE_QUINT", "")
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: model
    engine: quint
    spec: node/counter.qnt
    module: counter
    invariant: safe
    mode: both
    samples: 8
    max_steps: 6
    bmc_max_steps: 3
    seed: "2"
  - name: other
    engine: quint
    spec: other.qnt
    module: other
    invariant: ok
    mode: bmc
  - name: counter
    engine: go-conformance
    package: example.org/multi/node
    race: false
    tests: [TestCounter, TestMissing, TestNoCampaign, TestSkipped, TestFailed, TestChanged, TestEdit, TestData]
    implements: [model]
    links: [other]
`)
	writeModuleFile(t, root, "node/counter.qnt", `module counter { import base.* from "./base" }`)
	writeModuleFile(t, root, "other.qnt", "module other {}")
	writeModuleFile(t, root, "node/base.qnt", baseQnt)
	writeModuleFile(t, root, "node/testdata/bounds", "3")
	source := strings.Replace(brokenCampaign, `"context"`, `"context"; "os"`, 1)
	source = strings.Replace(source, "mbt.Run(t,", `if os.Getenv("VERGO_REQUIRE_QUINT")!="1"{t.Fatal("wrong policy")}
 if err:=os.WriteFile("ran",nil,0600);err!=nil{t.Fatal(err)}
 mbt.Run(t,`, 1)
	source = strings.Replace(source, "return &driver{}", `panic("driver constructed")`, 1)
	source = strings.Replace(source, `RegressionsDir:"saved"`, `RegressionsDir:"saved",Observe:[]string{"n"},Require:map[string]mbt.CoverageGate{"increment":mbt.Action("inc").AtLeast(1)}`, 1)
	writeModuleFile(t, root, "node/counter_test.go", source+`
func TestSkipped(t *testing.T){t.Skip("before mbt.Run")}
func TestFailed(t *testing.T){defer t.Error("cleanup failed");TestCounter(t)}
func TestData(t *testing.T){
 t.Cleanup(func(){if err:=os.WriteFile("testdata/bounds",[]byte("5"),0600);err!=nil{t.Error(err)}})
 TestCounter(t)
}
func TestEdit(t *testing.T){
 t.Cleanup(func(){if err:=os.WriteFile("extra_test.go",[]byte("package counter"),0600);err!=nil{t.Error(err)}})
 TestCounter(t)
}
func TestChanged(t *testing.T){
 t.Cleanup(func(){if err:=os.WriteFile("base.qnt",[]byte("module base {}"),0600);err!=nil{t.Error(err)}})
 TestCounter(t)
}
`)
	args := []string{"-target", "counter", "-test", "TestCounter"}
	moduleJSON(t, "", "plan", "counter")
	moduleJSON(t, "invalid_arguments", "inspect", "-target", "counter")
	moduleJSON(t, "inspect_failed", "inspect", "-target", "counter", "-test", "Test.*")
	if _, err := os.Stat("node/ran"); !os.IsNotExist(err) {
		t.Fatal("static plan or invalid selection ran the test")
	}
	inspect := func() inspectionReport {
		t.Helper()
		data := moduleJSON(t, "", append([]string{"inspect"}, args...)...)
		var r inspectionReport
		if err := json.Unmarshal(data, &r); err != nil || strings.Contains(string(data), "claim_tier") {
			t.Fatal(string(data), err)
		}
		return r
	}
	r := inspect()
	c := r.Campaign
	if r.Test != "TestCounter" || r.Race || !r.RequireQuint || r.SavedOnly || r.SpecSHA256 == "" ||
		c.Spec != "node/counter.qnt" || c.RegressionsDir != "node/saved" ||
		c.Traces != 2 || c.MaxSamples != 2 || c.MaxSteps != 6 || !c.Synctest || !slices.Equal(c.Observe, []string{"n"}) ||
		!slices.Equal(c.Gates, []conformance.GatePlan{{Name: "increment", Scope: "generated", MinTraces: 1}}) {
		t.Fatalf("inspection %+v", r)
	}
	if len(r.Models) != 2 || r.Models[0].Relation != "implements" || len(r.Models[0].ModelDifferences) != 0 ||
		!slices.Equal(r.Models[0].SimulationDifferences, []string{"max_samples", "seed"}) || r.Models[0].Plan.BMCMaxSteps != 3 ||
		r.Models[1].Relation != "links" ||
		!slices.Equal(r.Models[1].ModelDifferences, []string{"spec", "module", "invariant"}) || len(r.Models[1].SimulationDifferences) != 0 {
		t.Fatalf("comparisons %+v", r.Models)
	}
	if text := r.text(); !strings.Contains(text, "observe=n") || !strings.Contains(text, "scope=generated min_traces=1") || !strings.Contains(text, "bmc_max_steps=3") {
		t.Fatal(text)
	}
	if _, err := os.Stat(".vergo"); !os.IsNotExist(err) {
		t.Fatal("inspection wrote evidence")
	}
	writeModuleFile(t, root, "node/base.qnt", strings.Replace(baseQnt, "1000", "1001", 1))
	if next := inspect(); next.SpecSHA256 == r.SpecSHA256 {
		t.Fatal("ignored transitive edit")
	}
	for _, tc := range []struct{ name, want string }{
		{"TestMissing", "did not produce"},
		{"TestNoCampaign", "did not produce"},
		{"TestSkipped", "did not produce"},
		{"TestFailed", "cleanup failed"},
		{"TestChanged", "changed during inspection"},
		{"TestEdit", "Go test inputs changed"},
		{"TestData", "Go test inputs changed"},
	} {
		if got, _, err := inspectMBTModule(root, []string{"-target", "counter", "-test", tc.name}); err == nil || got != nil || !strings.Contains(err.Error(), tc.want) {
			t.Fatalf("%s got %v %v", tc.name, got, err)
		}
	}
}

func TestIncompleteInspection(t *testing.T) {
	root := t.TempDir()
	for _, r := range []conformance.ReplayResult{
		{Status: "inspected"},
		{Status: "passed", Campaign: &conformance.CampaignPlan{Observe: []string{}, TracesDir: "cases", Gates: []conformance.GatePlan{}}},
		{Status: "inspected", Campaign: &conformance.CampaignPlan{}},
		{Status: "inspected", TracesDir: "cases", Campaign: &conformance.CampaignPlan{Observe: []string{}, TracesDir: "cases", Gates: []conformance.GatePlan{{Name: "x", Scope: "generated", MinTraces: 1}}}},
		{Status: "inspected", ReplayCommand: "unexpected", TracesDir: "cases", Campaign: &conformance.CampaignPlan{Observe: []string{}, TracesDir: "cases", Gates: []conformance.GatePlan{}}},
		{Status: "inspected", Executed: 1, TracesDir: "cases", Campaign: &conformance.CampaignPlan{Observe: []string{}, TracesDir: "cases", Gates: []conformance.GatePlan{}}},
		{Status: "inspected", TracesDir: "../../outside", Campaign: &conformance.CampaignPlan{Observe: []string{}, TracesDir: "../../outside", Gates: []conformance.GatePlan{}}},
	} {
		if _, err := inspectedCampaign(root, filepath.Join(root, "node"), r); err == nil {
			t.Fatalf("accepted %+v", r)
		}
	}
}
