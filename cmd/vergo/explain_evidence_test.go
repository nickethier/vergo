package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/conformance"
)

func TestExplainBeforeFirstVerification(t *testing.T) {
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - {name: m, engine: quint, spec: missing.qnt, invariant: good}
  - {name: c, engine: go-conformance, package: ./missing, tests: [TestMBT], implements: [m]}
`)
	for _, id := range []string{"m", "c"} {
		var r evidenceExplanation
		if err := json.Unmarshal(moduleJSON(t, "", "explain", id), &r); err != nil || r.Passed || r.Evidence.Freshness != "missing" || r.Evidence.ClaimTier != "" || len(r.Plan.Assumptions) == 0 || r.Plan.Target != id {
			t.Fatal(err, r)
		}
		if id == "c" {
			if len(r.Plan.RuntimeSettings) == 0 || len(r.TestEvidence) != 1 || r.TestEvidence[0].Method != "unknown" ||
				r.TestEvidence[0].Status != "missing" || r.TestEvidence[0].NextCommand != "vergo verify c" {
				t.Fatal("missing runtime fields or method inferred without evidence", r)
			}
		} else if r.TestEvidence != nil {
			t.Fatal("unexpected test evidence for Quint")
		}
	}
	if _, err := os.Stat(".vergo"); !os.IsNotExist(err) {
		t.Fatal("inspection created a receipt directory")
	}
}

func TestExplainOrderRefutation(t *testing.T) {
	limits := conformance.ExhaustiveLimits()
	rep := conformanceReport{Artifacts: []conformance.Artifact{{Test: "TestLog", Method: "causal_exhaustive", Status: "refuted", Orders: 2, MaxOrders: 8, CausalLimits: &limits, Witness: []conformance.EventRef{{Node: "b", Seq: 1}, {Node: "a", Seq: 2}}}}}
	raw, _ := json.Marshal(rep)
	c := verificationCheck{Engine: engineConformance, Status: "conformance_failed", Freshness: "fresh", Report: raw, Implements: []string{"model"}}
	text := verificationSummary(verificationReport{Checks: []verificationCheck{c}}, true)
	if !strings.Contains(text, `unsafe prefix "b"#1 -> "a"#2`) || !strings.Contains(text, "orders=2 limit=8 exhausted=false") || !strings.Contains(text, "max_events=64") || strings.Contains(text, "model matched") {
		t.Fatal(text)
	}
}

func TestExplainModelAttribution(t *testing.T) {
	root := t.TempDir()
	p := plannedCheck{
		target:  manifest.Target{Name: "c", Tests: []string{"TestCampaign", "TestMonitor", "TestRecovery"}, Implements: []string{"protocol", "recovery"}},
		testDir: filepath.Join(root, "node"),
		relations: []manifest.Target{
			{Name: "protocol", Engine: engineQuint, Spec: "protocol.qnt", Module: "protocol", Invariant: "safe"},
			{Name: "recovery", Engine: engineQuint, Spec: "recovery.qnt", Module: "recovery", Invariant: "safe"},
			{Name: "kernel", Engine: "lean"},
		},
		check: verificationCheck{Engine: engineConformance, Rerun: "vergo verify c", Completed: true, Freshness: "fresh", Status: "conformance_passed",
			LinkStatuses: map[string]string{"protocol": "fresh", "recovery": "fresh"}},
	}
	// A subtest with identical selectors but saved cases only cannot
	// supply generated evidence. Never put its name into a command.
	rep := conformanceReport{Artifacts: []conformance.Artifact{
		{Version: 1, Test: "TestMonitor", Spec: "monitor.qnt", Module: "history", Method: "causal_exhaustive", Orders: 21, MaxOrders: 64, Exhausted: true, Kind: "trace", Status: "conformance_passed"},
		{Version: 1, Test: "TestRecovery/saved;unsafe", Method: "mbt", Kind: "mbt", Status: "conformance_passed", SavedTraces: 1, Spec: "../recovery.qnt", Module: "recovery", Invariant: "safe"},
		{Version: 1, Test: "TestRecovery/live", Method: "mbt", Kind: "mbt", Status: "conformance_passed", GeneratedTraces: 1, Spec: "../recovery.qnt", Module: "recovery", Invariant: "safe"},
		{Version: 1, Test: "TestCampaign", Method: "mbt", Kind: "mbt", Status: "conformance_passed", GeneratedTraces: 10, SavedTraces: 2, UniqueTraces: 11, Spec: "../protocol.qnt", Module: "protocol", Invariant: "safe",
			Coverage: []conformance.CoverageEntry{{Name: "retry", Scope: "generated", MinTraces: 1, ReachedTraces: 3, Passed: true}}},
	}}
	p.check.Report, _ = json.Marshal(rep)
	rows := p.testEvidence(root, true)
	if len(rows) != 4 || rows[0].Test != "TestCampaign" || len(rows[0].Models) != 2 || rows[0].Models[0].Match != "matched" ||
		rows[0].Models[1].Match != "unrelated" || rows[0].Campaign.Generated != 10 || rows[0].Campaign.Saved != 2 || !rows[0].Campaign.Coverage[0].Passed ||
		rows[0].NextCommand != "vergo inspect -target c -test TestCampaign" {
		t.Fatal(rows)
	}
	if rows[0].Spec != "../protocol.qnt" || rows[0].Module != "protocol" || rows[0].Invariant != "safe" ||
		rows[1].Spec != "monitor.qnt" || rows[1].Module != "history" {
		t.Fatal(rows)
	}
	if rows[1].Method != "causal_exhaustive" || rows[1].Models[0].Match != "unrelated" || rows[1].Campaign != nil || rows[1].NextCommand != p.check.Rerun ||
		rows[2].Models[1].Match != "unrelated" || rows[2].NextCommand != p.check.Rerun || rows[3].Models[1].Match != "matched" {
		t.Fatal(rows)
	}
	if err := monitorInspectionError(rows, "c", "TestMonitor"); err == nil || !strings.Contains(err.Error(), "vergo explain c") || !strings.Contains(err.Error(), "causal_exhaustive") {
		t.Fatal(err)
	}
	if err := monitorInspectionError(rows, "c", "TestCampaign"); err != nil {
		t.Fatal(err)
	}
	var b strings.Builder
	writeTestEvidence(&b, rows)
	if !strings.Contains(b.String(), "10 sequences from the model, 2 saved, 11 different, 1 of 1 requirements met") || !strings.Contains(b.String(), "recovery matched (link fresh)") {
		t.Fatal(b.String())
	}
	b.Reset()
	writeTestEvidence(&b, rows[1:2])
	if !strings.Contains(b.String(), "orders=21 cap=64 exhausted=true") || strings.Contains(b.String(), "inspect") {
		t.Fatal(b.String())
	}
	p.check.Status = "linked_target_unverified"
	p.check.LinkStatuses["recovery"] = "stale"
	rows = p.testEvidence(root, true)
	if rows[0].Models[0].Match != "matched" || rows[3].Models[1].Match != "unverified" ||
		rows[3].Models[1].Status != "stale" || rows[3].NextCommand != "vergo verify recovery" {
		t.Fatal(rows)
	}
	// The same status in a failed local receipt conveys no validated match.
	if row := p.testEvidence(root, false)[0]; row.Models[0].Match != "unverified" {
		t.Fatal(row)
	}
	p.check.Freshness = "stale"
	if err := monitorInspectionError(p.testEvidence(root, false), "c", "TestMonitor"); err != nil {
		t.Fatal(err)
	}
	for _, row := range p.testEvidence(root, false) {
		if row.Method != "unknown" || row.Spec != "" || row.Status != "stale" || row.Campaign != nil || row.Models != nil || row.NextCommand != p.check.Rerun {
			t.Fatal(row)
		}
	}
	p.check.Freshness = "fresh"
	p.check.Status = "conformance_error"
	original := string(p.check.Report)
	rep.Artifacts[3].Version = 2
	newVersion, _ := json.Marshal(rep)
	for name, raw := range map[string]string{
		"unsupported version": string(newVersion),
		"unknown field":       strings.Replace(original, `"test":"TestCampaign"`, `"test":"TestCampaign","unsupported":true`, 1),
	} {
		p.check.Report = []byte(raw)
		if row := p.testEvidence(root, false)[0]; row.Method != "unknown" || row.Campaign != nil || row.Models != nil {
			t.Fatal(name, row)
		}
	}
}
