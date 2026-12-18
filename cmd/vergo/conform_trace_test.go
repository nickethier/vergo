package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

func TestConformTraceArgs(t *testing.T) {
	verifyFixture(t)
	for _, flags := range [][]string{
		{"-traces", "0"}, {"-traces", "1", "-depth", "0"}, {"-depth", "3"},
		{"-samples", "2", "--traces=2"}, {"-traces", "1", "-oracle", "bad"},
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
