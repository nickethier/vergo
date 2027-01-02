package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/conformance"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestQuintReceiptRequiresExactBounds(t *testing.T) {
	p := plannedCheck{
		target: manifest.Target{Mode: "both", MaxSteps: 10, BMCMaxSteps: 4, Samples: 30, Seed: "42", Invariant: "safe"},
		check:  verificationCheck{Completed: true, Status: "checked_bounded", Inputs: &verificationInputs{GointVersion: "0.4.0", SpecSHA256: "abc"}},
	}
	for name, edit := range map[string]func(*quintReport){
		"original":         nil,
		"edited closure":   func(r *quintReport) { r.SpecSHA256 = "other" },
		"short simulation": func(r *quintReport) { r.Simulation.MaxSteps-- },
		"short BMC":        func(r *quintReport) { r.BMC.MaxSteps-- },
		"other backend":    func(r *quintReport) { r.BMC.Backend = "apalache" },
		"old receipt":      func(r *quintReport) { r.BMC.Backend, r.GointVersion = "", "" },
		"other goint":      func(r *quintReport) { r.GointVersion = "0.4.1" },
		"wrong seed":       func(r *quintReport) { r.Seed, r.Simulation.Seed = "43", "43" },
		"no samples":       func(r *quintReport) { r.Simulation.Samples = 0 },
	} {
		t.Run(name, func(t *testing.T) {
			r := quintReport{
				Domain: "quint_specification", Mode: "both", Status: "checked_bounded", Invariant: "safe",
				Seed: "42", GointVersion: "0.4.0", SpecSHA256: "abc",
				Simulation: &quintSimulation{Status: "simulated", Samples: 30, MaxSteps: 10, Seed: "42"},
				BMC:        &quintBMC{Status: "checked_bounded", Backend: "goint", MaxSteps: 4},
			}
			if edit != nil {
				edit(&r)
			}
			r.TrustBoundary = quintTrustBoundary(r.Mode, &r)
			p.check.Report, _ = json.Marshal(r)
			if p.validQuintReport() != (edit == nil) {
				t.Fatal("unexpected verdict")
			}
		})
	}
}

func TestMonitorAndMBTReceiptConsistency(t *testing.T) {
	root := t.TempDir()
	writeModuleFile(t, root, "base.qnt", baseQnt)
	writeModuleFile(t, root, "main.qnt", mainQnt)
	writeModuleFile(t, root, "events.log", "event")
	const savedCase = `{"states":[{"n":1},{"n":2,"mbt::actionTaken":"inc"}]}`
	writeModuleFile(t, root, "regs/x.itf.json", savedCase)
	sum, files, err := specClosureFiles(root, "main.qnt")
	if err != nil {
		t.Fatal(err)
	}
	files["events.log"], files["regs/x.itf.json"] = digest([]byte("event")), digest([]byte(savedCase))
	p := plannedCheck{testDir: root,
		target: manifest.Target{Package: ".", Tests: []string{"TestMonitor", "TestMBT"}},
		check:  verificationCheck{Completed: true, Status: "conformance_passed", Inputs: &verificationInputs{GointVersion: quint.GointVersion, Files: files}},
	}
	report := conformanceReport{
		Domain: "go_conformance", TrustBoundary: conformanceTrustBoundary, Package: ".", Race: true, Tests: p.target.Tests, Status: "conformance_passed", GointVersion: quint.GointVersion,
		Artifacts: []conformance.Artifact{
			{Version: 1, Kind: "trace", Method: "causal_monitor", Module: "main", Nodes: 2, Test: "TestMonitor", Status: "conformance_passed", Spec: "main.qnt", SpecSHA256: sum, GointVersion: quint.GointVersion, Ops: 2, Segments: 1, TraceFiles: map[string]string{"events.log": files["events.log"]}},
			{Version: 1, Kind: "mbt", Method: "mbt", SavedTraces: 1, UniqueTraces: 1, Test: "TestMBT", Status: "conformance_passed", TracesRun: 1, PassedTraces: 1,
				TraceDirs: map[string][]string{"regs": {"x.itf.json"}}, TraceFiles: map[string]string{"regs/x.itf.json": files["regs/x.itf.json"]},
				Coverage: []conformance.CoverageEntry{{Name: "retry", Scope: "saved", MinTraces: 1, ReachedTraces: 1, Passed: true}}},
		},
	}
	tr, err := itf.Parse([]byte(savedCase))
	if err != nil {
		t.Fatal(err)
	}
	report.Artifacts[1].Sources = map[string]conformance.SavedSource{"regs/x.itf.json": conformance.NewSavedSource(tr.ExecutionSHA256(), nil)}
	p.check.Inputs.ArtifactsSHA256 = artifactDigest(report.Artifacts)
	p.check.Report, _ = json.Marshal(report)
	if !p.validConformanceReport(root) {
		t.Fatal("rejected original")
	}
	for _, hidden := range []string{
		`"witness":[{"node":"a","seq":1}],"WITNESS":[],`,
		`"witness":[{"node":"a","seq":1}],"witness":[],`,
	} {
		q := p
		q.check.Report = bytes.Replace(p.check.Report, []byte(`"method":"causal_monitor"`), []byte(hidden+`"method":"causal_monitor"`), 1)
		if q.validConformanceReport(root) {
			t.Fatal("accepted contradictory witness", hidden)
		}
	}
	// Even a recomputed artifact hash cannot change saved execution identity.
	q := p
	in := *p.check.Inputs
	q.check.Inputs = &in
	var forged conformanceReport
	if err := json.Unmarshal(p.check.Report, &forged); err != nil {
		t.Fatal(err)
	}
	forged.Artifacts[1].Sources["regs/x.itf.json"] = conformance.NewSavedSource(digest([]byte("different")), nil)
	q.check.Report, _ = json.Marshal(forged)
	in.ArtifactsSHA256 = artifactDigest(forged.Artifacts)
	if q.validConformanceReport(root) {
		t.Fatal("accepted recomputed provenance")
	}
	delete(files, "base.qnt")
	if p.validConformanceReport(root) {
		t.Fatal("accepted missing import fingerprint")
	}
	files["base.qnt"] = digest([]byte(baseQnt))
	for name, edit := range map[string]func([]conformance.Artifact){
		"log digest":           func(a []conformance.Artifact) { a[0].TraceFiles["events.log"] = "bad" },
		"closure digest":       func(a []conformance.Artifact) { a[0].SpecSHA256 = "" },
		"missing trace":        func(a []conformance.Artifact) { a[1].TraceFiles = nil },
		"deleted gate":         func(a []conformance.Artifact) { a[1].Coverage = nil },
		"missed gate":          func(a []conformance.Artifact) { a[1].Coverage[0].ReachedTraces = 0 },
		"wrong trace method":   func(a []conformance.Artifact) { a[0].Method = "linearizability" },
		"zero nodes":           func(a []conformance.Artifact) { a[0].Nodes = 0 },
		"missing unique count": func(a []conformance.Artifact) { a[1].UniqueTraces = 0 },
		"saved as generated":   func(a []conformance.Artifact) { a[1].Coverage[0].Scope = "generated" },
		"unexpected timeline":  func(a []conformance.Artifact) { a[0].Timeline = []conformance.TimelineStep{{Action: "reset"}} },
		"unexpected failure":   func(a []conformance.Artifact) { a[0].FailurePath = "unexpected.itf.json" },
		"failed run":           func(a []conformance.Artifact) { a[1].FailedTraces = 1 },
	} {
		t.Run(name, func(t *testing.T) {
			q := p
			var r conformanceReport
			if err := json.Unmarshal(p.check.Report, &r); err != nil {
				t.Fatal(err)
			}
			edit(r.Artifacts)
			q.check.Report, _ = json.Marshal(r)
			if q.validConformanceReport(root) {
				t.Fatal("accepted contradictory artifact")
			}
		})
	}
}

func TestInputFreshness(t *testing.T) {
	saved := &verificationInputs{Files: map[string]string{"source": "old"}}
	restored := &verificationInputs{Files: map[string]string{"source": "old"}}
	edited := &verificationInputs{Files: map[string]string{"source": "new"}}
	for _, recorded := range []bool{false, true} {
		stale, pkg := "inputs_changed", "original"
		if recorded {
			stale, pkg = "stale_receipt", "other"
		}
		original := verificationCheck{Recorded: recorded, Package: "original", Inputs: saved}
		c := original
		if c.matchInputs(".", saved, "other", nil) || c.Status != stale || c.Package != pkg {
			t.Fatalf("package change: %+v", c)
		}
		c = original
		if c.matchInputs(".", edited, c.Package, nil) || c.Status != stale || c.Freshness != "stale" {
			t.Fatalf("edit: %+v", c)
		}
		if recorded {
			// A new status read starts again from the unchanged receipt.
			c = original
		}
		if c.matchInputs(".", restored, c.Package, nil) != recorded {
			t.Fatalf("restored: %+v", c)
		}
		c = original
		if c.matchInputs(".", saved, "other", errors.New("go list failed")) || c.Status != "freshness_unknown" || c.Freshness != "unknown" || c.Package != pkg {
			t.Fatalf("collection failure: %+v", c)
		}
		c = original
		if !c.matchInputs(".", restored, c.Package, nil) || c.Freshness == "fresh" || c.passes() {
			t.Fatalf("input match bypassed evidence validation: %+v", c)
		}
	}
}
