package main

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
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
		if id == "c" && len(r.Plan.RuntimeSettings) == 0 {
			t.Fatal("missing runtime fields")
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
