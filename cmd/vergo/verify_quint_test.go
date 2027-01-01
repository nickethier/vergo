package main

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

// requireQuint skips Quint-backed tests unless VERGO_REQUIRE_QUINT=1, which
// turns a missing Quint into a failure.
func requireQuint(t *testing.T) {
	t.Helper()
	if _, err := quint.Resolve(); err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatalf("Quint required: %v", err)
		}
		t.Skipf("Quint unavailable: %v", err)
	}
}

// requireBackend skips the test without the engine for bounded checks.
func requireBackend(t *testing.T, backend string) {
	t.Helper()
	requireQuint(t)
	if backend == quint.BackendApalache {
		if _, err := exec.LookPath("java"); err != nil {
			t.Skip("Apalache needs Java")
		}
		return
	}
	if _, err := quint.ResolveGoint(); err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatalf("goint required: %v", err)
		}
		t.Skipf("goint unavailable: %v", err)
	}
}

func writeModuleFile(t *testing.T, root, name, data string) {
	t.Helper()
	path := filepath.Join(root, filepath.FromSlash(name))
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(data), 0o644); err != nil {
		t.Fatal(err)
	}
}

func readModuleFile(t *testing.T, root, name string) string {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(name)))
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

// newMultiEngineModule creates a Go module that can import this repository's
// public pkg/mbt, so go-conformance targets emit real artifacts.
func newMultiEngineModule(t *testing.T) string {
	t.Helper()
	repo, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	sum, err := os.ReadFile(filepath.Join(repo, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "-mod=mod")
	t.Setenv("GOPROXY", "off")
	writeModuleFile(t, root, "go.mod", "module example.org/multi\n\ngo 1.26.0\n\nrequire github.com/nickethier/vergo/pkg v0.0.0\n\nreplace github.com/nickethier/vergo/pkg => "+repo+"/pkg\n")
	writeModuleFile(t, root, "go.sum", string(sum))
	return root
}

func checkReport(t *testing.T, raw json.RawMessage) verificationReport {
	t.Helper()
	var r verificationReport
	if err := json.Unmarshal(raw, &r); err != nil {
		t.Fatal(err)
	}
	return r
}

func findCheck(t *testing.T, r verificationReport, target string) verificationCheck {
	t.Helper()
	for _, c := range r.Checks {
		if c.Target == target {
			return c
		}
	}
	t.Fatalf("no check for %s in %+v", target, r.Checks)
	return verificationCheck{}
}

const baseQnt = "module base {\n  pure val limit = 1000\n}\n"

const mainQnt = `module main {
  import base.* from "./base"
  var x: int
  action init = x' = 0
  action step = all { x < limit, x' = x + 1 }
  val good = x >= 0 and x <= limit
  val moved = x > 0
  val never = x < 0
  val small = x < 3
}
`

func TestVerifyQuintTargets(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "spec/base.qnt", baseQnt)
	writeModuleFile(t, root, "spec/main.qnt", mainQnt)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: sim-good
    engine: quint
    spec: spec/main.qnt
    module: main
    invariant: good
    observations: [moved]
    samples: 20
    max_steps: 8
  - name: sim-vacuous
    engine: quint
    spec: spec/main.qnt
    module: main
    invariant: good
    observations: [never]
    samples: 20
    max_steps: 8
  - name: sim-refuted
    engine: quint
    spec: spec/main.qnt
    module: main
    invariant: small
    samples: 20
    max_steps: 8
`)
	r := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	good, vacuous, refuted := findCheck(t, r, "sim-good"), findCheck(t, r, "sim-vacuous"), findCheck(t, r, "sim-refuted")
	if r.Passed != 1 || r.Failed != 2 || good.Status != "simulated" || good.ClaimTier != "simulated" || good.Platform != "any" || good.Freshness != "fresh" ||
		good.Inputs.QuintVersion == "" || good.Inputs.Files["spec/base.qnt"] == "" || good.Inputs.Files["spec/main.qnt"] == "" || len(good.Report) == 0 {
		t.Fatalf("good = %+v inputs = %+v", good, good.Inputs)
	}
	if vacuous.Status != "vacuous_spec" || vacuous.ClaimTier != "" || !strings.Contains(vacuous.Error, "never") || refuted.Status != "refuted" || refuted.ClaimTier != "" {
		t.Fatalf("vacuous = %+v refuted = %+v", vacuous, refuted)
	}
	if !strings.Contains(refuted.Error, "<-- the invariant is false here") || !strings.Contains(refuted.Error, "  1  ") {
		t.Fatalf("no steps to the violation: %s", refuted.Error)
	}

	st := checkReport(t, moduleJSON(t, "evidence_incomplete", "status"))
	if g := findCheck(t, st, "sim-good"); g.Status != "simulated" || g.Freshness != "fresh" || g.ClaimTier != "simulated" || !g.Recorded {
		t.Fatalf("status good = %+v", g)
	}
	st = checkReport(t, moduleJSON(t, "", "status", "sim-good"))
	if st.Passed != 1 || st.Required != 1 {
		t.Fatalf("status = %+v", st)
	}

	var x evidenceExplanation
	if err := json.Unmarshal(moduleJSON(t, "", "explain", "sim-good"), &x); err != nil || !x.Passed || x.Evidence.ClaimTier != "simulated" || x.Plan.Quint.Samples != 20 {
		t.Fatal(err, x)
	}
	_, text, err := explainModule(root, []string{"sim-good"})
	if err != nil || !strings.Contains(text, "observation moved reached=true") || !strings.Contains(text, good.Inputs.SpecSHA256) {
		t.Fatal(err, text)
	}
	// An imported module is part of the evidence.
	writeModuleFile(t, root, "spec/base.qnt", strings.Replace(baseQnt, "1000", "1001", 1))
	st = checkReport(t, moduleJSON(t, "evidence_incomplete", "status", "sim-good"))
	if g := st.Checks[0]; g.Freshness != "stale" || g.ClaimTier != "" {
		t.Fatalf("after imported edit = %+v", g)
	}
	var stale evidenceExplanation
	if err := json.Unmarshal(moduleJSON(t, "", "explain", "sim-good"), &stale); err != nil || stale.Passed || stale.Evidence.ClaimTier != "" || stale.Evidence.Freshness != "stale" {
		t.Fatal(err, stale)
	}
	writeModuleFile(t, root, "spec/base.qnt", baseQnt)
	moduleJSON(t, "", "status", "sim-good")
}

func TestVerifyQuintBMCModes(t *testing.T) {
	const config = `version: 1
targets:
  - name: both-good
    engine: quint
    mode: both
    spec: spec/main.qnt
    module: main
    invariant: good
    observations: [moved]
    samples: 20
    max_steps: 6
    bmc_max_steps: 3
    bmc_backend: `
	for _, backend := range []string{quint.BackendGoint, quint.BackendApalache} {
		t.Run(backend, func(t *testing.T) {
			requireBackend(t, backend)
			root := newMultiEngineModule(t)
			writeModuleFile(t, root, "spec/base.qnt", baseQnt)
			writeModuleFile(t, root, "spec/main.qnt", mainQnt)
			writeModuleFile(t, root, "vergo.yaml", config+backend+"\n")
			r := checkReport(t, moduleJSON(t, "", "verify"))
			if c := r.Checks[0]; c.Status != "checked_bounded" || c.ClaimTier != "checked_bounded" || !strings.Contains(string(c.Report), `"backend":"`+backend+`"`) {
				t.Fatalf("both = %+v %s", c, c.Report)
			}
			if backend == quint.BackendApalache {
				return
			}
			// Evidence of one engine says nothing about the other's.
			writeModuleFile(t, root, "vergo.yaml", config+"apalache\n")
			if c := checkReport(t, moduleJSON(t, "evidence_incomplete", "status")).Checks[0]; c.Freshness != "stale" {
				t.Errorf("after a change of the engine: %+v", c)
			}
			writeModuleFile(t, root, "vergo.yaml", config+"goint\n")
			moduleJSON(t, "", "status")
			// goint takes no part in simulations, and nothing replaces it.
			t.Setenv("VERGO_GOINT_BIN", filepath.Join(root, "missing-goint"))
			if c := checkReport(t, moduleJSON(t, "verification_failed", "verify")).Checks[0]; c.ErrorCode != "tool_missing" || !strings.Contains(c.Error, "VERGO_GOINT_BIN") {
				t.Errorf("without goint: %+v", c)
			}
			writeModuleFile(t, root, "vergo.yaml", strings.Replace(strings.Split(config, "    bmc_max_steps")[0], "mode: both", "mode: sim", 1))
			moduleJSON(t, "", "verify")
		})
	}
}

func TestVerifyModelWithoutSteps(t *testing.T) {
	requireBackend(t, quint.BackendGoint)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "stuck.qnt", "module stuck {\n  var x: int\n  action init = x' = 0\n  action step = all { x > 0, x' = x }\n  val good = x == 0\n}\n")
	writeModuleFile(t, root, "vergo.yaml", "version: 1\ntargets:\n  - {name: stuck, engine: quint, mode: bmc, spec: stuck.qnt, module: stuck, invariant: good}\n")
	if c := checkReport(t, moduleJSON(t, "verification_failed", "verify")).Checks[0]; c.Status != "vacuous_spec" || !strings.Contains(c.Error, "never takes a step") {
		t.Errorf("%+v", c)
	}
}

func TestDoctorReportsQuint(t *testing.T) {
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	writeModuleFile(t, root, "go.mod", "module example.org/demo\n\ngo 1.25.0\n")
	var info map[string]string
	if err := json.Unmarshal(moduleJSON(t, "", "doctor"), &info); err != nil {
		t.Fatal(err)
	}
	for _, key := range []string{"quint", "goint", "apalache_java21"} {
		if info[key] == "" {
			t.Fatalf("doctor lacks %s: %v", key, info)
		}
	}
	if info["quint"] != "unavailable" && info["quint_bin"] == "" {
		t.Fatalf("doctor lacks quint_bin: %v", info)
	}
	// Quint's absence never fails a Lean-only module.
	t.Setenv("VERGO_QUINT_BIN", filepath.Join(root, "missing-quint"))
	if err := json.Unmarshal(moduleJSON(t, "", "doctor"), &info); err != nil || info["quint"] != "unavailable" {
		t.Fatalf("doctor = %v err = %v", info, err)
	}
}

const counterGo = "package conf\n\ntype Counter struct{ X int }\n\nfunc (c *Counter) Add() { c.X++ }\n"

const counterTest = `package conf

import (
	"context"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type driver struct{ c *Counter }

func (d *driver) Reset(context.Context) error { d.c = &Counter{}; return nil }
func (d *driver) Step(context.Context, string, itf.Picks) error {
	d.c.Add()
	return nil
}
func (d *driver) Snapshot(context.Context) (map[string]int, error) {
	return map[string]int{"x": d.c.X}, nil
}
func (d *driver) Close() error { return nil }

func TestCounterConformance(t *testing.T) {
	mbt.Run(t, mbt.Config[map[string]int]{
		Spec: "../spec/main.qnt", Module: "main", Invariant: "good",
		Traces: 5, MaxSteps: 5, Seed: "1", Observe: []string{"x"},
		NewDriver: func() mbt.Driver[map[string]int] { return &driver{} },
	})
}

// TestNoArtifact passes without exercising any conformance campaign.
func TestNoArtifact(t *testing.T) {}
`

func TestVerifyGoConformanceLinks(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "spec/base.qnt", baseQnt)
	writeModuleFile(t, root, "spec/main.qnt", mainQnt)
	writeModuleFile(t, root, "conf/counter.go", counterGo)
	writeModuleFile(t, root, "conf/counter_test.go", counterTest)
	manifestYAML := `version: 1
targets:
  - name: main-spec
    engine: quint
    spec: spec/main.qnt
    module: main
    invariant: good
    observations: [moved]
    samples: 20
    max_steps: 8
  - name: counter-conformance
    engine: go-conformance
    package: example.org/multi/conf
    tests: [TestCounterConformance]
    race: false
    links: [main-spec]
`
	writeModuleFile(t, root, "vergo.yaml", manifestYAML)

	r := checkReport(t, moduleJSON(t, "", "verify"))
	conf := findCheck(t, r, "counter-conformance")
	var rep conformanceReport
	if err := json.Unmarshal(conf.Report, &rep); err != nil {
		t.Fatal(err)
	}
	if r.Passed != 2 || conf.Status != "conformance_passed" || conf.ClaimTier != "conformance_passed" || conf.Freshness != "fresh" ||
		conf.LinkStatuses["main-spec"] != "fresh" || len(rep.Artifacts) == 0 || rep.Artifacts[0].Kind != "mbt" || rep.QuintVersion == "" ||
		conf.Inputs.Files["spec/main.qnt"] == "" || conf.Inputs.Files["spec/base.qnt"] == "" || conf.Inputs.Files["conf/counter_test.go"] == "" {
		t.Fatalf("conf = %+v inputs = %+v report = %s", conf, conf.Inputs, conf.Report)
	}

	st := checkReport(t, moduleJSON(t, "", "status"))
	if st.Passed != 2 || findCheck(t, st, "counter-conformance").Freshness != "fresh" {
		t.Fatalf("status = %+v", st)
	}

	// Editing the implementation stales only the conformance receipt.
	writeModuleFile(t, root, "conf/counter.go", counterGo+"\n// edited\n")
	st = checkReport(t, moduleJSON(t, "evidence_incomplete", "status"))
	if c := findCheck(t, st, "counter-conformance"); c.Freshness != "stale" || c.ClaimTier != "" {
		t.Fatalf("after Go edit = %+v", c)
	}
	if c := findCheck(t, st, "main-spec"); c.Freshness != "fresh" {
		t.Fatalf("spec after Go edit = %+v", c)
	}
	writeModuleFile(t, root, "conf/counter.go", counterGo)
	moduleJSON(t, "", "status")

	// Editing the test source also stales it, since the claim depends on the test.
	writeModuleFile(t, root, "conf/counter_test.go", counterTest+"\n// edited\n")
	st = checkReport(t, moduleJSON(t, "evidence_incomplete", "status", "counter-conformance"))
	if c := st.Checks[0]; c.Freshness != "stale" {
		t.Fatalf("after test edit = %+v", c)
	}
	writeModuleFile(t, root, "conf/counter_test.go", counterTest)

	// Editing the linked spec stales it and leaves the conformance result unverified.
	writeModuleFile(t, root, "spec/main.qnt", mainQnt+"\n// edited\n")
	st = checkReport(t, moduleJSON(t, "evidence_incomplete", "status"))
	spec, c := findCheck(t, st, "main-spec"), findCheck(t, st, "counter-conformance")
	if spec.Freshness != "stale" || c.Status != "linked_target_unverified" || c.ClaimTier != "" || c.LinkStatuses["main-spec"] != "stale" || !strings.Contains(c.Error, "main-spec") {
		t.Fatalf("after spec edit spec = %+v conformance = %+v", spec, c)
	}
	var explained evidenceExplanation
	if err := json.Unmarshal(moduleJSON(t, "", "explain", "counter-conformance"), &explained); err != nil || explained.Passed ||
		len(explained.TestEvidence) != 1 || explained.TestEvidence[0].Status != "stale" || explained.TestEvidence[0].Method != "unknown" ||
		explained.TestEvidence[0].Campaign != nil || explained.TestEvidence[0].Models != nil {
		t.Fatal("retained attribution for stale evidence", err, explained.TestEvidence)
	}
	// Verifying only the conformance target consults the linked target's stored receipt.
	r = checkReport(t, moduleJSON(t, "verification_failed", "verify", "counter-conformance"))
	if c := r.Checks[0]; c.Status != "linked_target_unverified" || c.LinkStatuses["main-spec"] != "stale" {
		t.Fatalf("verify conformance only = %+v", c)
	}
	// Re-verifying the linked target heals the derived link failure without rerunning go test.
	moduleJSON(t, "", "verify", "main-spec")
	st = checkReport(t, moduleJSON(t, "", "status"))
	if c := findCheck(t, st, "counter-conformance"); c.Status != "conformance_passed" || c.LinkStatuses["main-spec"] != "fresh" {
		t.Fatalf("conformance after spec reverify = %+v", c)
	}

	// Tests that emit no artifact fail closed.
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: silent
    engine: go-conformance
    package: ./conf
    tests: [TestNoArtifact]
    race: false
`)
	r = checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if c := r.Checks[0]; c.Status != "no_conformance_artifacts" || c.ClaimTier != "" {
		t.Fatalf("silent = %+v", c)
	}
}

func TestConformanceTestdataSymlinkAndTraceDirStaleness(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "conf/counter.go", counterGo)
	writeModuleFile(t, root, "conf/regs/r0.itf.json", `{"vars":["x"],"states":[{"x":{"#bigint":"0"}},{"x":{"#bigint":"1"},"mbt::actionTaken":"inc","mbt::nondetPicks":{}}]}`)
	writeModuleFile(t, root, "conf/counter_test.go", `package conf

import (
	"context"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type regDriver struct{ x int }

func (d *regDriver) Reset(context.Context) error { d.x = 0; return nil }
func (d *regDriver) Step(context.Context, string, itf.Picks) error { d.x++; return nil }
func (d *regDriver) Snapshot(context.Context) (map[string]int, error) {
	return map[string]int{"x": d.x}, nil
}
func (d *regDriver) Close() error { return nil }

func TestRegressionTrace(t *testing.T) {
	mbt.Run(t, mbt.Config[map[string]int]{
		RegressionsDir: "regs",
		NewDriver:      func() mbt.Driver[map[string]int] { return &regDriver{} },
	})
}
`)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: regs-only
    engine: go-conformance
    package: ./conf
    tests: [TestRegressionTrace]
    race: false
    require_quint: false
`)
	r := checkReport(t, moduleJSON(t, "", "verify"))
	if r.Passed != 1 || r.Checks[0].Inputs.Files["conf/regs/r0.itf.json"] == "" {
		t.Fatalf("verify = %+v inputs = %+v", r, r.Checks[0].Inputs)
	}
	// Removing a saved regression trace must stale the receipt.
	if err := os.Remove(filepath.Join(root, "conf", "regs", "r0.itf.json")); err != nil {
		t.Fatal(err)
	}
	st := checkReport(t, moduleJSON(t, "evidence_incomplete", "status"))
	if st.Checks[0].Freshness != "stale" {
		t.Fatalf("after removing regression trace: %+v", st.Checks[0])
	}

	var explained evidenceExplanation
	if err := json.Unmarshal(moduleJSON(t, "", "explain", "regs-only"), &explained); err != nil || explained.Passed ||
		len(explained.TestEvidence) != 1 || explained.TestEvidence[0].Status != "stale" || explained.TestEvidence[0].Method != "unknown" ||
		explained.TestEvidence[0].Campaign != nil || explained.TestEvidence[0].Models != nil {
		t.Fatal("retained attribution for stale evidence", err, explained.TestEvidence)
	}
	// Symlinked files under testdata must fail closed.
	outside := filepath.Join(t.TempDir(), "secret.txt")
	if err := os.WriteFile(outside, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(root, "conf", "testdata"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(root, "conf", "testdata", "link.txt")); err != nil {
		t.Fatal(err)
	}
	if _, _, err := conformanceTestFiles(root, "./conf"); err == nil {
		t.Fatal("conformanceTestFiles accepted symlink under testdata")
	}
}

func TestConformanceTestOnlyDependencyStalesReceipt(t *testing.T) {
	// Conformance runs on the host even when the caller normally cross-compiles.
	t.Setenv("GOOS", "js")
	t.Setenv("GOARCH", "wasm")
	root := newMultiEngineModule(t)
	writeModuleFile(t, root, "helper/helper.go", "package helper\nfunc Delta() int { return 1 }\n")
	writeModuleFile(t, root, "conf/counter.go", counterGo)
	writeModuleFile(t, root, "conf/regs/r0.itf.json", `{"vars":["x"],"states":[{"x":{"#bigint":"0"}},{"x":{"#bigint":"1"},"mbt::actionTaken":"inc","mbt::nondetPicks":{}}]}`)
	writeModuleFile(t, root, "conf/counter_test.go", `package conf

import (
	"context"
	"testing"

	"example.org/multi/helper"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type depDriver struct{ x int }

func (d *depDriver) Reset(context.Context) error { d.x = 0; return nil }
func (d *depDriver) Step(context.Context, string, itf.Picks) error {
	d.x += helper.Delta()
	return nil
}
func (d *depDriver) Snapshot(context.Context) (map[string]int, error) {
	return map[string]int{"x": d.x}, nil
}
func (d *depDriver) Close() error { return nil }

func TestHelperConformance(t *testing.T) {
	mbt.Run(t, mbt.Config[map[string]int]{
		RegressionsDir: "regs",
		NewDriver:      func() mbt.Driver[map[string]int] { return &depDriver{} },
	})
}
`)
	writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: dep-conf
    engine: go-conformance
    package: ./conf
    tests: [TestHelperConformance]
    race: true
    require_quint: false
`)
	r := checkReport(t, moduleJSON(t, "", "verify"))
	if r.Passed != 1 || r.Checks[0].Freshness != "fresh" {
		t.Fatalf("initial verify = %+v", r)
	}
	st := checkReport(t, moduleJSON(t, "", "status"))
	if st.Passed != 1 || st.Checks[0].Freshness != "fresh" {
		t.Fatalf("initial status = %+v", st)
	}
	// Editing a helper package imported ONLY by _test.go must stale the receipt.
	writeModuleFile(t, root, "helper/helper.go", "package helper\nfunc Delta() int { return 2 }\n")
	st = checkReport(t, moduleJSON(t, "evidence_incomplete", "status"))
	if st.Checks[0].Freshness != "stale" {
		t.Fatalf("after editing test-only dependency: %+v", st.Checks[0])
	}
	r = checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if r.Checks[0].Status != "conformance_failed" {
		t.Fatalf("verify after breaking test-only dependency = %+v", r.Checks[0])
	}
}

func TestConformanceTraceMutationAfterReplayRejected(t *testing.T) {
	t.Run("overwrite_after_replay", func(t *testing.T) {
		root := newMultiEngineModule(t)
		writeModuleFile(t, root, "conf/counter.go", counterGo)
		writeModuleFile(t, root, "conf/regs/r0.itf.json", `{"vars":["x"],"states":[{"x":{"#bigint":"0"}},{"x":{"#bigint":"1"},"mbt::actionTaken":"inc","mbt::nondetPicks":{}}]}`)
		writeModuleFile(t, root, "conf/counter_test.go", `package conf

import (
	"context"
	"os"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type mutDriver struct{ x int }

func (d *mutDriver) Reset(context.Context) error { d.x = 0; return nil }
func (d *mutDriver) Step(context.Context, string, itf.Picks) error { d.x++; return nil }
func (d *mutDriver) Snapshot(context.Context) (map[string]int, error) {
	return map[string]int{"x": d.x}, nil
}
func (d *mutDriver) Close() error { return nil }

func TestOverwriteAfterReplay(t *testing.T) {
	defer func() { _ = os.WriteFile("regs/r0.itf.json", []byte("{invalid json"), 0o600) }()
	mbt.Run(t, mbt.Config[map[string]int]{
		RegressionsDir: "regs",
		NewDriver:      func() mbt.Driver[map[string]int] { return &mutDriver{} },
	})
}
`)
		writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: mut-trace
    engine: go-conformance
    package: ./conf
    tests: [TestOverwriteAfterReplay]
    race: false
    require_quint: false
`)
		r := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
		if c := r.Checks[0]; c.Status != "inputs_changed" {
			t.Fatalf("overwrite after replay = %+v, want inputs_changed", c)
		}
	})

	t.Run("add_unreplayed_trace_after_replay", func(t *testing.T) {
		root := newMultiEngineModule(t)
		writeModuleFile(t, root, "conf/counter.go", counterGo)
		writeModuleFile(t, root, "conf/regs/r0.itf.json", `{"vars":["x"],"states":[{"x":{"#bigint":"0"}},{"x":{"#bigint":"1"},"mbt::actionTaken":"inc","mbt::nondetPicks":{}}]}`)
		writeModuleFile(t, root, "conf/counter_test.go", `package conf

import (
	"context"
	"os"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

type addDriver struct{ x int }

func (d *addDriver) Reset(context.Context) error { d.x = 0; return nil }
func (d *addDriver) Step(context.Context, string, itf.Picks) error { d.x++; return nil }
func (d *addDriver) Snapshot(context.Context) (map[string]int, error) {
	return map[string]int{"x": d.x}, nil
}
func (d *addDriver) Close() error { return nil }

func TestAddTraceAfterReplay(t *testing.T) {
	defer func() { _ = os.WriteFile("regs/r1.itf.json", []byte("{invalid json"), 0o600) }()
	mbt.Run(t, mbt.Config[map[string]int]{
		RegressionsDir: "regs",
		NewDriver:      func() mbt.Driver[map[string]int] { return &addDriver{} },
	})
}
`)
		writeModuleFile(t, root, "vergo.yaml", `version: 1
targets:
  - name: add-trace
    engine: go-conformance
    package: ./conf
    tests: [TestAddTraceAfterReplay]
    race: false
    require_quint: false
`)
		r := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
		if c := r.Checks[0]; c.Status != "inputs_changed" {
			t.Fatalf("add trace after replay = %+v, want inputs_changed", c)
		}
	})
}
