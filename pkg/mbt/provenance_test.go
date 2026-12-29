package mbt_test

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"maps"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

func TestSavedTraceIdentity(t *testing.T) {
	dir := t.TempDir()
	cfg := config(counter())
	cfg.SavedOnly, cfg.RegressionsDir = true, dir
	cfg.Module, cfg.Invariant = "counter", "safe"
	cfg.Spec = writeFile(t, dir, "counter.qnt", "module counter { val safe = true }")
	hash, _, err := quint.SpecClosureSHA256(cfg.Spec)
	if err != nil {
		t.Fatal(err)
	}
	id := conformance.ReplayResult{Test: t.Name(), Target: "counter-go", SpecSHA256: hash, Module: cfg.Module, Invariant: cfg.Invariant, Observe: cfg.Observe}
	data, err := conformance.BindTrace([]byte(traceJSON), id)
	if err != nil {
		t.Fatal(err)
	}
	const name = "case.itf.json"
	path := writeFile(t, dir, name, string(data))
	// The plain go test path has no manifest selector. Identity still
	// includes the test, projection, module, invariant and spec closure.
	t.Setenv(conformance.EnvTarget, "")
	t.Setenv("VERGO_QUINT_BIN", "missing")
	artifacts := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, artifacts)
	report := mbt.Run(t, cfg)
	out, err := conformance.ReadDir(artifacts)
	if err != nil || len(out) != 1 || out[0].AnnotatedTraces != 1 || report.AnnotatedTraces != 1 || report.SavedTraces != 1 || report.GeneratedTraces != 0 {
		t.Fatalf("saved-only campaign = %+v, artifacts = %v, err = %v", report, out, err)
	}
	want := mbt.SavedSource{
		Kind:            "promoted",
		ExecutionSHA256: parseTrace(t, traceJSON).ExecutionSHA256(),
		SourceSHA256:    fmt.Sprintf("%x", sha256.Sum256([]byte(traceJSON))),
	}
	if report.SavedSources[path] != want || out[0].Sources[path] != want || !want.Valid() {
		t.Fatalf("promoted source = %+v, artifact = %+v, want %+v", report.SavedSources, out[0].Sources, want)
	}
	// No driver may see a stale or malformed input, even offline.
	started := false
	cfg.NewDriver = func() mbt.Driver[map[string]int] { started = true; return counter() }
	reject := func(reason string) {
		t.Helper()
		r, err := mbt.Execute(t, cfg)
		if err == nil || r.TracesRun != 0 || len(r.Coverage) != 0 || started || !strings.Contains(err.Error(), reason) {
			t.Fatalf("expected %q, report=%+v err=%v started=%t", reason, r, err, started)
		}
		if _, err := mbt.ReplayFile(t, path, cfg); err == nil || !strings.Contains(err.Error(), reason) || started {
			t.Fatalf("ReplayFile expected %q, got %v", reason, err)
		}
		tr, err := itf.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		if result := mbt.ReplayTrace(t, name, path, 0, tr, cfg); result.DriverErr == nil || result.DriverErr.Phase != "provenance" || started {
			t.Fatalf("replayed bad provenance: %+v", result)
		}
	}
	t.Setenv(conformance.EnvTarget, "other")
	reject("another version of")
	t.Setenv(conformance.EnvTarget, id.Target)
	for _, c := range []struct{ old, new, reason string }{
		{id.Test, "other", "another version of"},
		{`"safe"`, `"unsafe"`, "another version of"},
		{`"counter"`, `"other"`, "another version of"},
		{`"x"`, `"y"`, "another version of"},
		{`"2"`, `"3"`, "execution differs"},
		{`"source_sha256"`, `"unrecognized"`, "unknown"},
		{`"target": "counter-go"`, `"target": null`, "invalid"},
		{`"execution_sha256"`, `"Execution_SHA256"`, "unknown"},
	} {
		changed := bytes.Replace(data, []byte(c.old), []byte(c.new), 1)
		if bytes.Equal(changed, data) {
			t.Fatalf("missing fixture fragment %q", c.old)
		}
		writeFile(t, dir, name, string(changed))
		reject(c.reason)
	}
	writeFile(t, dir, name, string(data))
	writeFile(t, dir, "counter.qnt", "module counter { val safe = false }")
	reject("another version of")
}

func TestHistoricalCasesCannotSatisfyDefaultGeneratedGate(t *testing.T) {
	if _, err := quint.Resolve(); err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	dir := t.TempDir()
	cfg := config(counter())
	cfg.RegressionsDir = dir
	cfg.Spec = writeFile(t, dir, "tiny.qnt", `module tiny {
  var x: int
  action init = x' = 0
  action add = {
    nondet amount = 1.to(1).oneOf()
    x' = x + amount
  }
  action step = any { add }
  val safe = x >= 0
}`)
	cfg.Module, cfg.Invariant, cfg.Traces, cfg.MaxSteps = "tiny", "safe", 2, 1
	writeFile(t, dir, "historical.itf.json", traceJSON)
	onlyHistorical := mbt.CoverageGate{MinTraces: 1, Pred: func(tr *itf.Trace) bool {
		return tr.States[1].Vars["hidden"] == true
	}}
	cfg.Require = map[string]mbt.CoverageGate{"current": onlyHistorical, "historical": onlyHistorical.In(mbt.Saved)}
	r, err := mbt.Execute(t, cfg)
	if err != nil || r.Status != "coverage_insufficient" || len(r.Coverage) != 2 || r.Coverage[0].Scope != mbt.Generated ||
		r.Coverage[0].ReachedTraces != 0 || !r.Coverage[1].Passed || r.AnnotatedTraces != 0 {
		t.Fatalf("historical case masked generation: %+v %v", r, err)
	}
}

func TestOfflineSavedSources(t *testing.T) {
	t.Setenv("VERGO_QUINT_BIN", "missing")
	artifacts := t.TempDir()
	t.Setenv(conformance.EnvArtifactDir, artifacts)
	cfg := config(counter())
	cfg.SavedOnly, cfg.RegressionsDir, cfg.TracesDir = true, t.TempDir(), t.TempDir()
	raw := writeFile(t, cfg.RegressionsDir, "one.itf.json", traceJSON)
	other := strings.ReplaceAll(traceJSON, `"2"`, `"3"`)
	// A legacy annotation has no execution digest. The artifact always
	// records the digest of the replayed states, even for a legacy case.
	legacy := fmt.Sprintf(`{"#meta":{"vergo":{"test":%q,"observe":["x"],"seed":"7"}},%s`, t.Name(), other[1:])
	annotated := writeFile(t, cfg.TracesDir, "one.itf.json", legacy)
	want := map[string]mbt.SavedSource{
		raw:       {Kind: "raw", ExecutionSHA256: parseTrace(t, traceJSON).ExecutionSHA256()},
		annotated: {Kind: "annotated", ExecutionSHA256: parseTrace(t, other).ExecutionSHA256(), Seed: "7"},
	}
	report := mbt.Run(t, cfg)
	out, err := conformance.ReadDir(artifacts)
	if err != nil || len(out) != 1 || !maps.Equal(out[0].Sources, want) || !maps.Equal(report.SavedSources, want) {
		t.Fatalf("sources = %+v, artifacts = %+v, want %+v, err = %v", report.SavedSources, out, want, err)
	}
	for _, s := range want {
		if !s.Valid() {
			t.Fatalf("rejected %+v", s)
		}
	}
}

func TestInvalidSavedSources(t *testing.T) {
	sum := parseTrace(t, traceJSON).ExecutionSHA256()
	for _, s := range []mbt.SavedSource{
		{Kind: "generated", ExecutionSHA256: sum},
		{Kind: "raw"},
		{Kind: "raw", ExecutionSHA256: sum, Seed: "42"},
		{Kind: "annotated", ExecutionSHA256: sum, SourceSHA256: sum},
		{Kind: "promoted", ExecutionSHA256: sum},
		{Kind: "promoted", ExecutionSHA256: sum, SourceSHA256: strings.Repeat("x", 64)},
	} {
		if s.Valid() {
			t.Fatalf("accepted %+v", s)
		}
	}
}
