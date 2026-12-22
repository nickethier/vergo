package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func TestConformCLI(t *testing.T) {
	requireLeanForVerify(t)
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	if err := os.RemoveAll(filepath.Join(root, ".vergo")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	sample := func(flag, fresh, property string) {
		t.Helper()
		var buf bytes.Buffer
		if err := run([]string{"conform", "-target", "take", "-seed", "42", "-samples", "12", flag}, &buf); err != nil {
			t.Fatal(err, buf.String())
		}
		var out struct {
			Status string
			Result []sampleReport
		}
		if err := json.Unmarshal(buf.Bytes(), &out); err != nil || len(out.Result) != 1 || out.Status != "ok" {
			t.Fatal(err, buf.String())
		}
		r := out.Result[0]
		if r.Status != "passed" || r.Compared != 12 || r.Mismatched != 0 || r.Freshness != fresh || r.Property != property || r.Evidence.Seed != 42 || (property == "model_proved") != (r.Scope == modelScope) {
			t.Fatal(buf.String())
		}
	}
	sample("-json", "missing", "unknown")
	if _, err := runVerificationJSON(t, "verify", "take"); err != nil {
		t.Fatal(err)
	}
	sample("--json", "fresh", "model_proved")
	writeVerifyFixture(t, "verify/TakeProof.lean", "-- stale\n")
	sample("--json", "stale", "unknown")
}

// Compiled Go reports err != nil and the Lean model reports its flag.
func TestConformErrorResults(t *testing.T) {
	requireLeanForVerify(t)
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/conformance/m45_errors")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	for _, target := range []string{"percent", "drain"} {
		var buf bytes.Buffer
		if err := run([]string{"conform", "-target", target, "-seed", "42", "-samples", "40", "--json"}, &buf); err != nil {
			t.Fatal(err, buf.String())
		}
		var out struct {
			Status string
			Result []sampleReport
		}
		if err := json.Unmarshal(buf.Bytes(), &out); err != nil || len(out.Result) != 2 || out.Status != "ok" {
			t.Fatal(err, buf.String())
		}
		for _, r := range out.Result {
			if r.Status != "passed" || r.Compared != 40 || r.Mismatched != 0 {
				t.Fatal(buf.String())
			}
		}
	}
}

func TestConformIncomplete(t *testing.T) {
	root := verifyFixture(t)
	var out bytes.Buffer
	if err := run([]string{"conform", "-target", "left", "-samples", "0", "--json"}, &out); err == nil || !json.Valid(out.Bytes()) {
		t.Fatal(err, out.String())
	}
	file, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	checks, err := verificationPlan(file, []string{"left"})
	if err != nil {
		t.Fatal(err)
	}
	var r sampleReport
	var sampleErr error
	err = withVerificationPlatform(checks[0].check.Platform, func() {
		sampleErr = sampleTarget(root, checks[0], conform.GenerateOptions{Seed: 73, Samples: 2, MaxAttempts: 3, Admit: func(conform.Case) (string, error) { return "outside", nil }}, &r)
	})
	if err != nil || !errors.Is(sampleErr, conform.ErrAttempts) || r.Attempts != 3 || r.Discarded["outside"] != 3 || r.Compared != 0 {
		t.Fatal(err, sampleErr, r)
	}
	e := r.Evidence
	if e.Seed != 73 || e.Generator != conform.GeneratorVersion || e.Build == "" || e.Contract == "" || e.Model != "" {
		t.Fatalf("generation failure evidence: %+v", e)
	}
}

func TestConformMissingLeanEvidence(t *testing.T) {
	verifyFixture(t)
	goPath, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", filepath.Dir(goPath))
	if _, err := exec.LookPath("lean"); err == nil {
		t.Skip("Go and Lean share a tool directory")
	}
	var buf bytes.Buffer
	err = run([]string{"conform", "-target", "left", "-samples", "2", "-seed", "42", "--json"}, &buf)
	var failure *moduleFailure
	if !errors.As(err, &failure) || failure.Code != "incomplete" {
		t.Fatal(err, buf.String())
	}
	var out struct{ Result []sampleReport }
	if err := json.Unmarshal(buf.Bytes(), &out); err != nil || len(out.Result) != 2 {
		t.Fatal(err, buf.String())
	}
	for _, r := range out.Result {
		if r.Status != "incomplete" || r.Attempts != 2 || r.Compared != 0 || !strings.Contains(r.Error, "lean") {
			t.Fatal(buf.String())
		}
		e := r.Evidence
		if e.Seed != 42 || e.Generator != conform.GeneratorVersion || e.Build == "" || e.Contract == "" || e.Model == "" {
			t.Errorf("%s missing runner failure evidence: %+v", r.Platform, e)
		}
	}
}

func TestConformArtifact(t *testing.T) {
	root := t.TempDir()
	p := conform.Plan{PostState: []conform.Field{{Path: "postState[0].N", Type: "uint64", Bits: 64}}}
	cs := []conform.Case{{Version: 1, ID: "a"}}
	l := conform.Observation{Version: 1, ID: "a", Status: core.Returned, PostState: []string{"0"}}
	g := l
	g.PostState = []string{"1"}
	r := sampleReport{Evidence: conform.Evidence{Build: "build", Contract: "contract", Model: "model", Generator: 1, Seed: 42}}
	for range 2 {
		if err := recordComparison(root, p, cs, []conform.Observation{l}, []conform.Observation{g}, &r); err != nil {
			t.Fatal(err)
		}
		if r.Path != "postState[0].N" || r.Mismatched != 1 {
			t.Fatal(r)
		}
	}
	b, err := os.ReadFile(filepath.Join(root, r.Artifact))
	if err != nil {
		t.Fatal(err)
	}
	a, err := p.Decode(bytes.NewReader(b))
	if err != nil || a.Evidence != r.Evidence || a.Records[0].Go.PostState[0] != "1" {
		t.Fatal(a, err)
	}
}
