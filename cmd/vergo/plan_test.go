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

func TestResolvedQuintPlan(t *testing.T) {
	root := t.TempDir()
	writeModuleFile(t, root, "vergo.yaml", `version: 1
platforms: [linux/amd64]
targets:
  - {name: default, engine: quint, spec: m.qnt, invariant: ok}
  - {name: dedicated, engine: quint, spec: m.qnt, invariant: ok, mode: bmc, bmc_max_steps: 23}
  - {name: shared, engine: quint, spec: m.qnt, invariant: ok, mode: bmc, max_steps: 8}
  - {name: both, engine: quint, spec: m.qnt, invariant: ok, mode: both, samples: 10, max_steps: 8, bmc_max_steps: 3}
  - {name: conf, engine: go-conformance, package: ., tests: [TestX], implements: [both]}
`)
	result, human, err := planModule(root, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(human, "bmc_max_steps=23") || !strings.Contains(human, "implements=[both]") {
		t.Fatal(human)
	}
	checks := result.(planReport).Checks
	for i, want := range [][3]int{{1000, 20, 0}, {0, 0, 23}, {0, 0, 8}, {10, 8, 3}} {
		q := checks[i].Quint
		if got := [3]int{q.Samples, q.MaxSteps, q.BMCMaxSteps}; got != want {
			t.Fatalf("entry %d: %v, want %v", i, got, want)
		}
	}
	if _, err := os.Stat(filepath.Join(root, receiptDirectory)); !os.IsNotExist(err) {
		t.Fatal("plan should not write receipts")
	}
	if _, _, err := planModule(root, []string{"missing"}); err == nil {
		t.Fatal("accepted unknown target")
	}

	// A receipt computed with the old default bound must not validate.
	p := plannedCheck{target: manifest.Target{Mode: "bmc", BMCMaxSteps: 23, Invariant: "ok"}, check: verificationCheck{
		Status: "checked_bounded", Completed: true, Inputs: &verificationInputs{QuintVersion: "0.35.0", GointVersion: "0.4.0", SpecSHA256: "a"},
	}}
	for _, n := range []int{5, 23} {
		rep := quintReport{Domain: "quint_specification", Status: "checked_bounded", Mode: "bmc", Invariant: "ok", SpecSHA256: "a", QuintVersion: "0.35.0", GointVersion: "0.4.0", BMC: &quintBMC{Status: "checked_bounded", Backend: "goint", MaxSteps: n}}
		rep.TrustBoundary = quintTrustBoundary("bmc", &rep)
		p.check.Report, _ = json.Marshal(rep)
		if p.validQuintReport() != (n == 23) {
			t.Fatalf("unexpected verdict for depth %d", n)
		}
	}
}

func TestImplementsRequiresMatchingCampaign(t *testing.T) {
	root := t.TempDir()
	m := manifest.Target{Name: "m", Engine: "quint", Module: "model", Spec: "model.qnt", Invariant: "ok"}
	p := plannedCheck{testDir: filepath.Join(root, "node"), target: manifest.Target{Package: "./node", Tests: []string{"TestMBT"}, Implements: []string{"m"}}, relations: []manifest.Target{m}}
	for name, edit := range map[string]func(*conformance.Artifact){
		"same":            nil,
		"wrong path":      func(a *conformance.Artifact) { a.Spec = "model.qnt" },
		"wrong module":    func(a *conformance.Artifact) { a.Module = "other" },
		"wrong invariant": func(a *conformance.Artifact) { a.Invariant = "other" },
		"saved only":      func(a *conformance.Artifact) { a.GeneratedTraces = 0 },
		"unlisted test":   func(a *conformance.Artifact) { a.Test = "TestMBTExtra" },
		"trace only":      func(a *conformance.Artifact) { a.Kind = "trace" },
	} {
		t.Run(name, func(t *testing.T) {
			a := conformance.Artifact{Test: "TestMBT/sub", Kind: "mbt", Spec: "../model.qnt", Module: "model", Invariant: "ok", GeneratedTraces: 2}
			if edit != nil {
				edit(&a)
			}
			if err := p.checkRelationships(root, []conformance.Artifact{a}); (err != nil) != (edit != nil) {
				t.Fatalf("unexpected check outcome %v", err)
			}
		})
	}
}

func TestKernelRelationExcludesTestDependencies(t *testing.T) {
	root := t.TempDir()
	t.Setenv("GOWORK", "off")
	writeModuleFile(t, root, "go.mod", "module example.org/x\n\ngo 1.26.0\n")
	writeModuleFile(t, root, "kernel/kernel.go", "package kernel\n")
	writeModuleFile(t, root, "node/node.go", "package node\n")
	writeModuleFile(t, root, "node/node_test.go", "package node\nimport _ \"example.org/x/kernel\"\n")
	race := false
	p := plannedCheck{target: manifest.Target{Package: "./node", Race: &race, UsesKernel: []string{"k"}}, relations: []manifest.Target{{Name: "k", Package: "./kernel", Engine: "lean"}}}
	if err := p.checkRelationships(root, nil); err == nil || !strings.Contains(err.Error(), "non-test") {
		t.Fatalf("unexpected test-only verdict %v", err)
	}
	writeModuleFile(t, root, "node/node.go", "package node\nimport _ \"example.org/x/kernel\"\n")
	if err := p.checkRelationships(root, nil); err != nil {
		t.Fatal(err)
	}
}

func TestReplayHintOnlyAutomaticMBTFiles(t *testing.T) {
	target := manifest.Target{Name: "outbox", Tests: []string{"TestCampaign"}}
	for _, tc := range []struct {
		path, test string
		want       bool
	}{
		{".vergo/failures/mbt-abc123.itf.json", "TestCampaign", true},
		{".vergo/failures/mbt-abc123.itf.json", "TestOther", false},
		{".vergo/failures/mbt-abc123.itf.json", "TestCampaign/case", false},
		{".vergo/failures/mbt-$(echo).itf.json", "TestCampaign", false},
		{"../trace.itf.json", "TestCampaign", false},
	} {
		hint := replayHint(target, []conformance.Artifact{{Kind: "mbt", Test: tc.test, FailurePath: tc.path, Status: "mismatch"}})
		if (hint != "") != tc.want || tc.want && !strings.Contains(hint, "vergo replay -target outbox -test TestCampaign "+tc.path) {
			t.Errorf("unexpected hint for %+v: %q", tc, hint)
		}
	}
	a := conformance.Artifact{Kind: "mbt", Test: "TestCampaign", FailurePath: ".vergo/failures/mbt-a.itf.json", Status: "mismatch", RegressionsDir: "testdata/x"}
	a.Timeline = []conformance.TimelineStep{{Step: longRun + 1}}
	if hint := replayHint(target, []conformance.Artifact{a}); !strings.Contains(hint, "in the same way: vergo shrink -target outbox -test TestCampaign .vergo/failures/mbt-a.itf.json\n") {
		t.Fatalf("no hint to shorten a long run: %s", hint)
	}
	a.Timeline = nil
	if hint := replayHint(target, []conformance.Artifact{a}); strings.Contains(hint, "vergo shrink") || !strings.HasSuffix(hint, "vergo regress add -target outbox -test TestCampaign -expect itf .vergo/failures/mbt-a.itf.json") {
		t.Error(hint)
	}
}

func TestReplayTimelineWithoutCommand(t *testing.T) {
	target := manifest.Target{Name: "counter", Tests: []string{"TestCounter"}}
	a := conformance.Artifact{Kind: "mbt", Status: "mismatch", Test: "TestCounter/sub", FailurePath: "custom.itf.json", Failure: &conformance.Failure{Kind: conformance.FailMismatch}, Timeline: []conformance.TimelineStep{{Action: "reset", Changes: "n = 0", Mismatch: true}}}
	if hint := replayHint(target, []conformance.Artifact{a}); hint != "" {
		t.Fatal(hint)
	}
	// Whatever go test prints beside the recorded failure stays visible.
	output := "--- FAIL: TestCounter (0.1s)\n    --- FAIL: TestCounter/sub (0.1s)\n        a_test.go:9: " + conformance.Recorded + "\n--- FAIL: TestOther (0.0s)\n    a_test.go:20: lost\nFAIL\nFAIL\texample.org/x\t0.2s\nFAIL\n"
	text := explainedFailure([]conformance.Artifact{a}, []byte(output))
	if !strings.Contains(text, "start:  n = 0   <-- they differ here") || !strings.HasSuffix(text, "go test also printed:\n--- FAIL: TestOther (0.0s)\n    a_test.go:20: lost") {
		t.Fatal(text)
	}
	if text := explainedFailure([]conformance.Artifact{{Status: "conformance_passed"}}, []byte("WARNING: DATA RACE")); text != "" {
		t.Fatal(text)
	}
}

func TestCampaignWarnings(t *testing.T) {
	a := conformance.Artifact{Test: "TestCounter", Status: "conformance_passed", GeneratedTraces: 50, UniqueTraces: 1, LongestTrace: 3, MaxSteps: 25, Seed: "1", SeedFixed: true}
	var out strings.Builder
	writeCampaign(&out, a)
	for _, want := range []string{"50 sequences from the model, 1 of them different, with up to 3 steps", "Most sequences were repeats", "No sequence got past step 3 of 25", "sets Seed to 1"} {
		if !strings.Contains(out.String(), want) {
			t.Errorf("missing %q in\n%s", want, &out)
		}
	}
	a.UniqueTraces, a.LongestTrace, a.SeedFixed = 50, 25, false
	out.Reset()
	writeCampaign(&out, a)
	if strings.Contains(out.String(), "⚠") || strings.Contains(out.String(), "Seed") {
		t.Error(out.String())
	}
}

func TestArtifactScopes(t *testing.T) {
	a := conformance.Artifact{Version: 1, Kind: "mbt", Method: "mbt", Test: "TestG", Spec: "m.qnt", SpecSHA256: "sum", QuintVersion: "0.35.0", MaxSteps: 5, MaxSamples: 3, GeneratedTraces: 3, UniqueTraces: 2, PassedTraces: 3, TracesRun: 3, Seed: "1", Coverage: []conformance.CoverageEntry{{Name: "gate", MinTraces: 2, ReachedTraces: 3, Passed: true, Scope: "generated"}}}
	if !consistentArtifact(a) {
		t.Fatal("rejected generated campaign")
	}
	a.Coverage[0].Scope = "unique"
	if consistentArtifact(a) {
		t.Fatal("gate exceeds number of unique executions")
	}
	a.Coverage[0].ReachedTraces = 2
	a.MaxSamples = 2
	if consistentArtifact(a) {
		t.Fatal("generated traces exceed sampling budget")
	}
}

func TestPlanBMCObservations(t *testing.T) {
	root := t.TempDir()
	writeModuleFile(t, root, "vergo.yaml", `version: 1
platforms: [linux/amd64]
targets:
  - {name: shared, engine: quint, spec: m.qnt, module: m, invariant: ok, mode: bmc, max_steps: 7, bmc_observations: [second]}
  - {name: split, engine: quint, spec: m.qnt, module: m, invariant: ok, mode: both, max_steps: 64, observations: [first], bmc_max_steps: 9, bmc_backend: apalache, bmc_observations: [first, second]}
  - {name: legacy, engine: quint, spec: m.qnt, module: m, invariant: ok, mode: both, observations: [first]}
`)
	result, human, err := planModule(root, nil)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(human, "bmc_max_steps=7 bmc_backend=goint bmc_observations=[second]") ||
		!strings.Contains(human, "observations=[first] bmc_max_steps=9 bmc_backend=apalache bmc_observations=[first second]") ||
		strings.Count(human, "bmc_observations=") != 2 {
		t.Fatal(human)
	}
	q := result.(planReport).Checks
	if q[0].Quint.Samples != 0 || q[0].Quint.BMCMaxSteps != 7 || strings.Join(q[0].Quint.BMCObservations, ",") != "second" ||
		q[1].Quint.MaxSteps != 64 || q[1].Quint.BMCMaxSteps != 9 || strings.Join(q[1].Quint.Observations, ",") != "first" ||
		strings.Join(q[1].Quint.BMCObservations, ",") != "first,second" || q[2].Quint.BMCObservations != nil {
		t.Fatal(human)
	}
	raw, err := json.Marshal(result)
	if err != nil || strings.Count(string(raw), `"bmc_observations":`) != 2 {
		t.Fatal(err, string(raw))
	}
}
