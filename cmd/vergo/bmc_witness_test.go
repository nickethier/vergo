package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestBoundedWitnessReceipt(t *testing.T) {
	const state = `"vars":["x"],"states":[{"#meta":{"index":0},"x":{"#bigint":"0"}}]}`
	t.Run("apalache", func(t *testing.T) {
		checkWitnessReceipt(t, quint.BackendApalache, "0.35.0", `{"#meta":{"format":"ITF","varTypes":{"x":"Int"}},`+state)
	})
	t.Run("goint", func(t *testing.T) {
		checkWitnessReceipt(t, quint.BackendGoint, "", `{"#meta":{"format":"ITF","format-description":"x","description":"Created by goint","source":"m.qnt","status":"observed"},`+state)
	})
}

func checkWitnessReceipt(t *testing.T, backend, quintVersion, initial string) {
	root := t.TempDir()
	path, sum, err := saveWitness(root, []byte(initial))
	if err != nil {
		t.Fatal(err)
	}
	in := &verificationInputs{QuintVersion: quintVersion, GointVersion: "0.4.0", SpecSHA256: "closure", Files: map[string]string{path: sum}}
	p := plannedCheck{target: manifest.Target{Mode: "bmc", Module: "main", Invariant: "safe", BMCMaxSteps: 3, BMCBackend: backend, BMCObservations: []string{"start"}},
		check: verificationCheck{Completed: true, Status: "checked_bounded", Inputs: in}}
	for name, edit := range map[string]func(*boundedObservation){
		"initial":       nil,
		"wrong goal":    func(w *boundedObservation) { w.Name = "other" },
		"not reached":   func(w *boundedObservation) { w.Reached = false },
		"wrong backend": func(w *boundedObservation) { w.Backend = "rust" },
		"other backend": func(w *boundedObservation) {
			w.Backend = map[string]string{quint.BackendGoint: quint.BackendApalache, quint.BackendApalache: quint.BackendGoint}[backend]
		},
		"wrong bound":    func(w *boundedObservation) { w.MaxSteps++ },
		"outside bound":  func(w *boundedObservation) { *w.Step = 4 },
		"missing step":   func(w *boundedObservation) { w.Step = nil },
		"wrong step":     func(w *boundedObservation) { *w.Step = 1 },
		"unbound digest": func(w *boundedObservation) { w.SHA256 = digest([]byte("different")) },
		"path escape":    func(w *boundedObservation) { w.ITF = "../other.json" },
	} {
		t.Run(name, func(t *testing.T) {
			w := boundedObservation{Name: "start", Backend: backend, MaxSteps: 3, Reached: true, Step: new(int), ITF: path, SHA256: sum}
			if edit != nil {
				edit(&w)
			}
			rep := quintReport{Domain: "quint_specification", Mode: "bmc", Module: "main", Invariant: "safe", Status: p.check.Status, QuintVersion: in.QuintVersion, GointVersion: in.GointVersion, SpecSHA256: in.SpecSHA256,
				BMC: &quintBMC{Status: p.check.Status, Backend: backend, MaxSteps: 3}, BMCObservations: []boundedObservation{w}}
			rep.TrustBoundary = quintTrustBoundary(rep.Mode, &rep)
			p.check.Report, _ = json.Marshal(rep)
			// Even if the report digest is recomputed, independently check
			// selectors, bounds and the reached step against the file.
			current := &verificationInputs{Files: map[string]string{}}
			collectWitnesses(root, current, p.check.Report)
			in.ArtifactsSHA256 = current.ArtifactsSHA256
			if got := p.validQuintReport() && current.Files[path] == sum; got != (edit == nil) {
				t.Fatalf("accepted=%t", got)
			}
		})
	}
}

func TestVerifyBoundedObservations(t *testing.T) {
	for _, backend := range []string{quint.BackendGoint, quint.BackendApalache} {
		t.Run(backend, func(t *testing.T) { checkBoundedObservations(t, backend) })
	}
}

func checkBoundedObservations(t *testing.T, backend string) {
	requireBackend(t, backend)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "base.qnt", baseQnt)
	writeModuleFile(t, root, "main.qnt", strings.ReplaceAll(mainQnt, "val moved", "observation moved"))
	config := `version: 1
targets:
  - name: counter
    engine: quint
    spec: main.qnt
    module: main
    mode: both
    invariant: good
    observations: [moved]
    samples: 3
    max_steps: 5
    bmc_max_steps: 2
    bmc_observations: [moved]
`
	if backend != quint.BackendGoint {
		config += "    bmc_backend: " + backend + "\n"
	}
	writeModuleFile(t, root, "vergo.yaml", config)
	c := checkReport(t, moduleJSON(t, "", "verify")).Checks[0]
	var r quintReport
	if err := json.Unmarshal(c.Report, &r); err != nil || c.ClaimTier != "checked_bounded" || len(r.BMCObservations) != 1 || len(r.Observations) != 1 {
		t.Fatal(err, c.Error, string(c.Report))
	}
	w := r.BMCObservations[0]
	if !w.Reached || w.Step == nil || *w.Step != 1 || w.MaxSteps != 2 || w.Backend != backend || r.BMC.Backend != backend || r.GointVersion != quint.GointVersion || (r.QuintVersion != "") != (backend == quint.BackendApalache) || r.Simulation.MaxSteps != 5 || r.BMC.MaxSteps != 2 {
		t.Fatal(w, r)
	}
	for _, mode := range []checkMode{explainRecorded, readEvidence} {
		_, text, err := inspectModule(root, []string{"counter"}, mode)
		if strings.Contains(text, "Model witness moved, step 0 → 1 (no MBT replay)") != (mode == explainRecorded) {
			t.Fatalf("unexpected witness comparison in %v: %s", mode, text)
		}
		if err != nil || !strings.Contains(text, "bounded observation moved max_steps=2 reached at step 1") || !strings.Contains(text, "simulation observation moved reached=true") {
			t.Fatal(err, text)
		}
	}
	stale := func() {
		t.Helper()
		got := checkReport(t, moduleJSON(t, "evidence_incomplete", "status")).Checks[0]
		if got.Freshness != "stale" || got.ClaimTier != "" {
			t.Fatalf("expected stale evidence, got %+v", got)
		}
	}
	receipt := readModuleFile(t, root, c.Receipt)
	edited := strings.Replace(receipt, `"step":1`, `"step":2`, 1)
	if edited == receipt {
		t.Fatal("missing witness step")
	}
	writeModuleFile(t, root, c.Receipt, edited)
	stale()
	writeModuleFile(t, root, c.Receipt, receipt)
	data := readModuleFile(t, root, w.ITF)
	if digest([]byte(data)) != w.SHA256 {
		t.Fatal("wrong witness digest")
	}
	writeModuleFile(t, root, w.ITF, data+"\n")
	stale()
	if err := os.Remove(filepath.Join(root, w.ITF)); err != nil {
		t.Fatal(err)
	}
	stale()
	writeModuleFile(t, root, w.ITF, data)
	writeModuleFile(t, root, "base.qnt", baseQnt+"\n")
	stale()
	writeModuleFile(t, root, "base.qnt", baseQnt)
	moduleJSON(t, "", "status")
	// The same simulation passes but the required bounded goal is unreachable.
	writeModuleFile(t, root, "main.qnt", strings.ReplaceAll(readModuleFile(t, root, "main.qnt"), "val never", "observation never"))
	writeModuleFile(t, root, "vergo.yaml", strings.Replace(config, "bmc_observations: [moved]", "bmc_observations: [never]", 1))
	missed := checkReport(t, moduleJSON(t, "verification_failed", "verify")).Checks[0]
	if missed.Status != "vacuous_spec" || missed.ClaimTier != "" || !strings.Contains(missed.Error, "never") {
		t.Fatal(missed)
	}
	moduleJSON(t, "evidence_incomplete", "status")
}

func TestRecoveryWitnessDiff(t *testing.T) {
	data, err := os.ReadFile("../../pkg/shared/quint/testdata/recovery.itf.json")
	if err != nil {
		t.Fatal(err)
	}
	root := t.TempDir()
	path, sum, err := saveWitness(root, data)
	if err != nil {
		t.Fatal(err)
	}
	step := 8
	rows := []boundedObservation{{Name: "staleAfterRestart", Backend: quint.BackendApalache, MaxSteps: 8, Step: &step, Reached: true, ITF: path, SHA256: sum}}
	diffs, err := explainWitnesses(root, rows)
	if err != nil || len(diffs) != 1 || len(diffs[0].Changes) != 6 {
		t.Fatal(err, diffs)
	}
	if d := diffs[0].Changes[2]; d.Path != "decisions[2]" || d.Got != "false" {
		t.Fatal(d)
	}
	writeModuleFile(t, root, path, strings.Replace(string(data), "[true,true,false]", "[true,false,true]", 1))
	if _, err := explainWitnesses(root, rows); err == nil {
		t.Fatal("displayed modified witness")
	}
	in := &verificationInputs{Files: map[string]string{}}
	report, _ := json.Marshal(quintReport{BMCObservations: rows})
	collectWitnesses(root, in, report)
	if len(in.Files) != 0 {
		t.Fatal("accepted modified witness")
	}
}
