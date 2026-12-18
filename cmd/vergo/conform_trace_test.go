package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestConformTraceArgs(t *testing.T) {
	verifyFixture(t)
	for _, flags := range [][]string{
		{"-traces", "0"}, {"-traces", "1", "-depth", "0"}, {"-depth", "3"},
		{"-samples", "2", "--traces=2"}, {"-traces", "1", "-admit", "bad"},
	} {
		var out bytes.Buffer
		err := run(append([]string{"conform", "--json", "-target", "left"}, flags...), &out)
		var failure *moduleFailure
		if !errors.As(err, &failure) || failure.Code != "invalid_arguments" || !json.Valid(out.Bytes()) {
			t.Fatal(flags, err, out.String())
		}
	}
}

func TestConformTracesCLI(t *testing.T) {
	requireLeanForVerify(t)
	if runtime.GOOS != "linux" {
		t.Skip("Linux test wrapper")
	}
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Fatal(err)
	}
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	call := func(want error) traceReport {
		t.Helper()
		var out bytes.Buffer
		err := run([]string{"conform", "-target", "events", "-traces", "3", "-depth", "5", "-seed", "42", "--json"}, &out)
		if !errors.Is(err, want) {
			t.Fatal(err, out.String())
		}
		var response struct{ Result []traceReport }
		if err := json.Unmarshal(out.Bytes(), &response); err != nil || len(response.Result) != 1 {
			t.Fatal(err, out.String())
		}
		return response.Result[0]
	}
	r := call(nil)
	if r.Status != "passed" || r.Completed != 3 || r.Compared != 15 || r.First != nil || r.Evidence.Seed != 42 {
		t.Fatal(r)
	}
	// Perturb only the second event's serialized Lean observation. The CLI
	// must report a disagreement, not a driver failure or a missing step.
	bin := t.TempDir()
	t.Setenv("VERGO_TEST_LEAN", lean)
	t.Setenv("PATH", bin+":"+os.Getenv("PATH"))
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(`#!/bin/sh
set -eu
if [ "${2-}" = "--run" ] && [ "${3-}" = "Driver.lean" ]; then
 sed -i 's/(id :: observation)/(id :: (if id == "1\/2" then observation.set 1 "12345" else observation))/' Driver.lean
fi
exec "$VERGO_TEST_LEAN" "$@"
`), 0700); err != nil {
		t.Fatal(err)
	}
	r = call(errDivergence)
	if r.Status != "diverged" || r.First == nil || r.First.Step != 2 || r.Compared != 2 || r.First.Path != "result[0].Remaining" {
		t.Fatal(r)
	}
	data, err := os.ReadFile(r.Artifact)
	if err != nil {
		t.Fatal(err)
	}
	var saved struct {
		Kind    string
		Version int
		Initial []string
		Prefix  []struct {
			Step int
			Path string
		}
	}
	if err := json.Unmarshal(data, &saved); err != nil || saved.Kind != "machine-trace" || saved.Version != 1 || len(saved.Initial) != 1 || len(saved.Prefix) != 2 || saved.Prefix[1].Path != r.First.Path || saved.Prefix[0].Step != 1 {
		t.Fatal(err, string(data))
	}
}

func TestTraceOracleCLI(t *testing.T) {
	requireLeanForVerify(t)
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	const path = "verify/EventsOracle.lean"
	call := func(status string) traceReport {
		t.Helper()
		var b bytes.Buffer
		err := run([]string{"conform", "-target", "events", "-oracle", path, "-traces", "2", "-depth", "6", "--json"}, &b)
		var response struct{ Result []traceReport }
		if json.Unmarshal(b.Bytes(), &response) != nil || len(response.Result) != 1 || response.Result[0].Status != status || (err == nil) != (status == "passed") || errors.Is(err, errDivergence) != (status == "oracle_violation") {
			t.Fatal(err, b.String())
		}
		return response.Result[0]
	}
	r := call("passed")
	if r.Oracle == nil || r.Oracle.Checked != 12 || r.OracleSHA == "" || r.Oracle.Backend != "" {
		t.Fatal(r)
	}
	const header = `abbrev TraceState := Nat
def traceNext (_ : Nat) (_ : String) (_ _ : List String) : List Nat := []
def traceInitial (_ : List String) : List Nat := `
	writeVerifyFixture(t, path, header+"[1]")
	r = call("oracle_violation")
	if r.Oracle.Backend != "both" || r.First.Step != 1 || r.Compared != 1 || r.Artifact == "" {
		t.Fatal(r)
	}
	var saved struct {
		Kind   string
		Prefix []json.RawMessage
	}
	data, err := os.ReadFile(r.Artifact)
	if err != nil || json.Unmarshal(data, &saved) != nil || saved.Kind != "machine-oracle-trace" || len(saved.Prefix) != 1 {
		t.Fatal(err, string(data))
	}
	writeVerifyFixture(t, path, header+"[]")
	r = call("oracle_violation")
	if r.First.Step != 0 || r.First.Path != "oracle.initial" || r.Compared != 0 {
		t.Fatal(r)
	}
	writeVerifyFixture(t, path, header+"List.range 1025")
	r = call("incomplete")
	if r.First != nil || r.Artifact != "" || !strings.Contains(r.Error, "budget exceeded") {
		t.Fatal(r)
	}
}
