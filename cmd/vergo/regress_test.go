package main

import (
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
)

func TestRegressWorkflow(t *testing.T) {
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: counter
    engine: go-conformance
    package: example.org/multi/node
    race: false
    require_quint: false
    tests: [TestCounter]
`)
	writeModuleFile(t, root, "node/counter.qnt", "module counter {}")
	writeModuleFile(t, root, "node/counter.go", "package counter")
	const raw = `{"states":[{"n":0},{"n":1,"mbt::actionTaken":"inc"}]}`
	writeModuleFile(t, root, "input.itf.json", raw)
	// No generation in this fixture. Exercise both standalone replay and
	// real receipt discovery without an installed Quint.
	src := strings.Replace(brokenCampaign, `Seed:"1",Traces:2, MaxSteps:6`, `SavedOnly:true`, 1)
	writeModuleFile(t, root, "node/counter_test.go", src)
	add := []string{"add", "-target", "counter", "-expect", "itf", "input.itf.json"}
	if _, _, err := regressModule(root, []string{"add", "-target", "counter", "input.itf.json"}); err == nil {
		t.Fatal("implicit expectation")
	}
	if _, _, err := regressModule(root, add); !errors.Is(err, errDivergence) {
		t.Fatalf("promoted faulty case: %v", err)
	}
	if _, err := os.Stat("node/saved"); !os.IsNotExist(err) {
		t.Fatalf("created directory before passing: %v", err)
	}
	writeModuleFile(t, root, "node/counter_test.go", strings.Replace(src, "d.n+=2", "d.n++", 1))
	got, _, err := regressModule(root, add)
	if err != nil {
		t.Fatal(err)
	}
	report := got.(regressionReport)
	entry := report.Cases[0]
	if entry.Status != "added" || entry.Steps != 1 || entry.SHA256 == report.SourceSHA256 || report.SourceSHA256 != digest([]byte(raw)) || filepath.Dir(entry.Path) != "node/saved" {
		t.Fatal(report)
	}
	data := readModuleFile(t, root, entry.Path)
	if digest([]byte(data)) != entry.SHA256 || !strings.Contains(data, report.SourceSHA256) {
		t.Fatal(data)
	}
	if _, _, err := regressModule(root, add); err == nil || !strings.Contains(err.Error(), "already saved") {
		t.Fatal(err)
	}
	if readModuleFile(t, root, entry.Path) != data {
		t.Fatal("overwrote case")
	}
	if _, err := os.Stat(".vergo"); !os.IsNotExist(err) {
		t.Fatal("unexpected evidence")
	}
	for _, op := range []string{"list", "check"} {
		r, _, err := dispatchModule("regress", []string{op, "-target", "counter"}, nil)
		if err != nil || !r.(regressionReport).Cases[0].Annotated {
			t.Fatal(r, err)
		}
	}
	t.Setenv("VERGO_REQUIRE_QUINT", "")
	if _, msg, err := verifyModule(root, nil, false, nil); err != nil || !strings.Contains(msg, "tried 1 saved sequence, and none from the model") {
		t.Fatal(msg, err)
	}
	x, text, err := explainModule(root, []string{"counter"})
	if err != nil || !x.(evidenceExplanation).Passed || !strings.Contains(text, "promoted execution_sha256="+entry.Execution) || !strings.Contains(text, "source_sha256="+report.SourceSHA256) {
		t.Fatal(err, text)
	}
	writeModuleFile(t, root, "node/counter.qnt", "module counter { val newDomain = true }")
	if _, _, err := regressModule(root, []string{"check", "-target", "counter"}); err == nil || !strings.Contains(err.Error(), "another version of the model") || !strings.Contains(err.Error(), "vergo regress update -target counter -test TestCounter") {
		t.Fatalf("missed drift: %v", err)
	}
	// Inspection reports the current test even with a stale receipt and
	// an incompatible saved trace. It cannot refresh either one.
	stale := func() verificationCheck {
		t.Helper()
		check := findCheck(t, checkReport(t, moduleJSON(t, "evidence_incomplete", "status")), "counter")
		if check.Freshness != "stale" || check.ClaimTier != "" {
			t.Fatalf("expected stale receipt: %+v", check)
		}
		return check
	}
	path := stale().Receipt
	before := readModuleFile(t, root, path)
	current, _, err := inspectMBTModule(root, []string{"-target", "counter", "-test", "TestCounter"})
	if err != nil || !current.(inspectionReport).SavedOnly || current.(inspectionReport).Campaign.RegressionsDir != "node/saved" {
		t.Fatal(current, err)
	}
	if readModuleFile(t, root, stale().Receipt) != before {
		t.Fatal("inspection changed the stale receipt")
	}
	if _, msg, err := verifyModule(root, nil, false, nil); err == nil || !strings.Contains(msg, "vergo regress update -target counter -test TestCounter") {
		t.Fatal(msg, err)
	}
}

func TestRegressSymlink(t *testing.T) {
	dir := t.TempDir()
	if err := os.Symlink(t.TempDir(), filepath.Join(dir, "saved")); err != nil {
		t.Skip(err)
	}
	base, err := os.OpenRoot(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer base.Close()
	if _, err := regressionFiles(base, "saved/missing"); err == nil || errors.Is(err, os.ErrNotExist) {
		t.Fatalf("redirect accepted: %v", err)
	}
}

func TestExhaustiveEvidence(t *testing.T) {
	a := conformance.Artifact{Version: 1, Kind: "trace", Method: "causal_exhaustive", Module: "credit", Spec: "credit.qnt", SpecSHA256: "sum", QuintVersion: "0.35.0", Nodes: 2, Ops: 2, Segments: 1, Orders: 2, MaxOrders: 2, Exhausted: true, CausalSHA256: digest([]byte("graph"))}
	limits := conformance.ExhaustiveLimits()
	a.CausalLimits = &limits
	if !consistentArtifact(a) {
		t.Fatal("rejected complete artifact")
	}
	for _, edit := range []func(*conformance.Artifact){
		func(a *conformance.Artifact) { a.Exhausted = false },
		func(a *conformance.Artifact) { a.CausalLimits = nil },
		func(a *conformance.Artifact) { a.CausalLimits = &conformance.CausalLimits{} },
		func(a *conformance.Artifact) { a.Witness = []conformance.EventRef{{Node: "a", Seq: 1}} },
		func(a *conformance.Artifact) { a.MaxOrders = 1 },
		func(a *conformance.Artifact) { a.Orders = 0 },
		func(a *conformance.Artifact) { a.Nodes = 1 },
		func(a *conformance.Artifact) { a.CausalSHA256 = "" },
		func(a *conformance.Artifact) { a.Method = "causal_monitor" },
		func(a *conformance.Artifact) { a.AnnotatedTraces = 1 },
	} {
		b := a
		edit(&b)
		if consistentArtifact(b) {
			t.Fatalf("accepted %+v", b)
		}
	}
}

func TestTemporalPreflight(t *testing.T) {
	for _, args := range [][]string{nil, {"-spec", "x.qnt"}, {"-spec", "x.qnt", "-property", "p", "-timeout", "0s"}} {
		if _, _, err := temporalModule(args); err == nil {
			t.Fatal(args)
		}
	}
}

func TestRegressDirectoryChanged(t *testing.T) {
	dir := t.TempDir()
	root, err := os.OpenRoot(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	out, err := openRegressionDir(root, "a/b")
	if err != nil {
		t.Fatal(err)
	}
	out.Close()
	if err := root.WriteFile("a/b/new.itf.json", []byte("changed"), 0600); err != nil {
		t.Fatal(err)
	}
	if checkSnapshot(root, []string{"a/b"}, nil) == nil {
		t.Fatal("missed new case")
	}
	if err := root.Symlink("a/b", "alias"); err != nil {
		t.Skip(err)
	}
	if out, err := openRegressionDir(root, "alias"); err == nil {
		out.Close()
		t.Fatal("followed substituted symlink")
	}
}

func TestSavedAnnotationAgainstLegacyArtifact(t *testing.T) {
	root := t.TempDir()
	raw := []byte(`{"states":[{"n":0},{"n":1,"mbt::actionTaken":"inc"}]}`)
	bound, err := conformance.BindTrace(raw, conformance.ReplayResult{Target: "counter", Test: "TestCounter"})
	if err != nil {
		t.Fatal(err)
	}
	writeModuleFile(t, root, "saved/x.itf.json", string(bound))
	var p plannedCheck
	p.testDir = root
	p.target.Name = "counter"
	p.target.Tests = []string{"TestCounter"}
	a := conformance.Artifact{Version: 1, Kind: "mbt", Method: "mbt", Status: "conformance_passed", Test: "TestCounter", PassedTraces: 1, TracesRun: 1, SavedTraces: 1, UniqueTraces: 1, TraceDirs: map[string][]string{"saved": {"x.itf.json"}}, TraceFiles: map[string]string{"saved/x.itf.json": digest(bound)}}
	outcome := func() string {
		in := verificationInputs{Files: map[string]string{}}
		status, _ := p.conformanceOutcome(root, &in, &conformanceReport{Artifacts: []conformance.Artifact{a}}, nil, nil, nil)
		return status
	}
	if got := outcome(); got != "input_error" {
		t.Fatalf("unreported annotation: %s", got)
	}
	a.AnnotatedTraces = 1
	tr, err := itf.Parse(bound)
	if err != nil {
		t.Fatal(err)
	}
	a.Sources = map[string]conformance.SavedSource{"saved/x.itf.json": {Kind: "promoted", ExecutionSHA256: tr.ExecutionSHA256(), SourceSHA256: digest(raw)}}
	if got := outcome(); got != "conformance_passed" {
		t.Fatalf("matching metadata: %s", got)
	}
	p.target.Name = "different"
	if got := outcome(); got != "input_error" {
		t.Fatalf("accepted different target: %s", got)
	}
}
