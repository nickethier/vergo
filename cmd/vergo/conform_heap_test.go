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

	"github.com/nickethier/vergo/internal/conform"
)

func heapModuleFixture(t *testing.T) {
	t.Helper()
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/conformance/m16_memory")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	writeVerifyFixture(t, "vergo.yaml", `version: 1
targets:
  - name: update
    package: .
    func: Update
    contract: verify/Update.lean
    proof: verify/UpdateProof.lean
`)
	writeVerifyFixture(t, "heap.json", `{"version":1,"cases":[
 {"id":"shared","objects":[["7","9"]],"roots":[1,1],"args":["3"]},
 {"id":"distinct","objects":[["7","9"],["7","9"]],"roots":[1,2],"args":["3"]}
]}`)
}

func heapCommand(t *testing.T, want error, dst any, args ...string) {
	t.Helper()
	var buf bytes.Buffer
	err := run(append(args, "--json"), &buf)
	if !errors.Is(err, want) {
		t.Fatal(err, buf.String())
	}
	var out struct{ Result json.RawMessage }
	if err := json.Unmarshal(buf.Bytes(), &out); err != nil {
		t.Fatal(err, buf.String())
	}
	if err := json.Unmarshal(out.Result, dst); err != nil {
		t.Fatal(err, buf.String())
	}
}

func TestHeapCLI(t *testing.T) {
	requireLeanForVerify(t)
	heapModuleFixture(t)
	var rows []sampleReport
	heapCommand(t, nil, &rows, "conform", "-target", "update", "-heap", "heap.json")
	if len(rows) != 1 {
		t.Fatal(rows)
	}
	row := rows[0]
	if row.Status != "passed" || row.Compared != 2 || row.Mismatched != 0 || row.Freshness != "missing" || row.Property != "unknown" || row.Artifact == "" {
		t.Fatal(row)
	}
	data, err := os.ReadFile(row.Artifact)
	if err != nil {
		t.Fatal(err)
	}
	a, err := conform.DecodeHeapArtifact(data)
	if err != nil || a.Evidence != row.Evidence || len(a.Records) != 2 || a.Records[0].Go.Post[1][0] != "11" || a.Records[1].Go.Post[1][0] != "8" {
		t.Fatal(err, a)
	}
	var replay replayReport
	heapCommand(t, nil, &replay, "replay", row.Artifact)
	if replay.Status != "passed" || replay.Reproduced != 2 || replay.Current.Compared != 2 || replay.Historical.Mismatched != 0 || replay.Saved != row.Evidence {
		t.Fatal(replay)
	}
	if b, err := os.ReadFile(row.Artifact); err != nil || !bytes.Equal(data, b) {
		t.Fatal("changed original artifact", err)
	}
	for _, flag := range []string{"-allow-drift", "-shrink", "-budget=2"} {
		if _, _, err := replayModule(".", []string{flag, row.Artifact}); err == nil {
			t.Fatal("accepted", flag)
		}
	}
	// Refuse drift before invoking either backend, even when the shape is unchanged.
	for _, field := range []*string{&a.Evidence.Build, &a.Evidence.Model, &a.Evidence.Contract} {
		saved := *field
		*field = digest([]byte("another fingerprint"))
		name, err := saveArtifact(".", "heap-", a)
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := replayModule(".", []string{name}); err == nil || !strings.Contains(err.Error(), "changed heap") {
			t.Fatal("expected fingerprint error", err)
		}
		*field = saved
	}
	a.Plan.Package = "../other"
	bad, err := saveArtifact(".", "heap-", a)
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := replayModule(".", []string{bad}); err == nil || !strings.Contains(err.Error(), "incompatible heap plan") {
		t.Fatal("expected plan error", err)
	}
}

func TestHeapCLIRejectInputs(t *testing.T) {
	heapModuleFixture(t)
	for _, flags := range [][]string{{"-seed", "42"}, {"-samples", "1"}, {"-oracle", "spec.lean"}, {"-domain", "heap.json"}, {"-admit", "admit.lean"}, {"-traces", "1"}, {"-fuzz", "1s"}, {"-heap", "heap.json"}} {
		args := append([]string{"-target", "update", "-heap", "heap.json"}, flags...)
		if _, _, err := conformModule(".", args); err == nil {
			t.Fatal("accepted", args)
		}
	}
	for _, path := range []string{"../outside", ".", "invalid.json"} {
		writeVerifyFixture(t, "invalid.json", `{"version":1,"cases":[]}`)
		if _, _, err := conformModule(".", []string{"-target", "update", "-heap", path}); err == nil {
			t.Fatal("accepted", path)
		}
	}
	writeVerifyFixture(t, "invalid.json", `{"version":1,"cases":[{"id":"bad","roots":[1,2],"objects":[["1","2"]],"args":["3"]}]}`)
	out, _, err := conformModule(".", []string{"-target", "update", "-heap", "invalid.json"})
	if err == nil || errors.Is(err, errDivergence) || out == nil {
		t.Fatal(err, out)
	}
	r := out.([]sampleReport)[0]
	if r.Status != "incomplete" || r.Compared != 0 || r.Artifact != "" {
		t.Fatal(r)
	}
}

func TestHeapCLIDivergence(t *testing.T) {
	requireLeanForVerify(t)
	if runtime.GOOS != "linux" {
		t.Skip("Linux Lean driver wrapper")
	}
	heapModuleFixture(t)
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Fatal(err)
	}
	bin := t.TempDir()
	path := os.Getenv("PATH")
	t.Setenv("VERGO_TEST_LEAN", lean)
	t.Setenv("PATH", bin+":"+path)
	// Corrupt only the second root's post-state in the distinct case.
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(`#!/bin/sh
set -eu
if [ "${2-}" = "--run" ] && [ "${3-}" = "Driver.lean" ]; then
 sed -i 's/(id :: output)/(id :: (if id == "distinct" then output.set 5 "99" else output))/' Driver.lean
fi
exec "$VERGO_TEST_LEAN" "$@"
`), 0700); err != nil {
		t.Fatal(err)
	}
	var rows []sampleReport
	heapCommand(t, errDivergence, &rows, "conform", "-target", "update", "-heap", "heap.json")
	r := rows[0]
	if r.Status != "diverged" || r.Mismatched != 1 || r.HeapFirst == nil || r.HeapFirst.Case.ID != "distinct" || r.Artifact == "" {
		t.Fatal(r)
	}
	var replay replayReport
	heapCommand(t, errDivergence, &replay, "replay", r.Artifact)
	if replay.Current.Mismatched != 1 || replay.Reproduced != 2 || replay.HeapFirst == nil {
		t.Fatal(replay)
	}
	t.Setenv("PATH", path)
	var fixed replayReport
	heapCommand(t, nil, &fixed, "replay", r.Artifact)
	if fixed.Recorded.Mismatched != 1 || fixed.Historical.Mismatched != 1 || fixed.Current.Mismatched != 0 || fixed.Reproduced != 1 {
		t.Fatal(fixed)
	}
}
