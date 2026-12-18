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
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

// Change only the observed output. Both runners and the input fingerprints
// still go through the real CLI paths.
func shrinkMutation(t *testing.T) {
	t.Helper()
	requireLeanForVerify(t)
	if runtime.GOOS != "linux" {
		t.Skip("Linux test wrapper")
	}
	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Fatal(err)
	}
	bin := t.TempDir()
	t.Setenv("VERGO_TEST_LEAN", lean)
	t.Setenv("PATH", bin+":"+os.Getenv("PATH"))
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(`#!/bin/sh
set -eu
if [ "${2-}" = "--run" ] && [ "${3-}" = "Driver.lean" ]; then
 sed -i 's/(id :: observation)/(id :: (if method == "Quota.Take" \&\& xs.head? == some "0" then observation.set 1 "99" else observation))/;s/(id :: output)/(id :: output.set 1 "99")/' Driver.lean
fi
exec "$VERGO_TEST_LEAN" "$@"
`), 0700); err != nil {
		t.Fatal(err)
	}
}

func reducedFile(t *testing.T, name string, args ...string) []byte {
	t.Helper()
	original, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if err := run(append(append([]string{"replay", "--json", "-shrink"}, args...), name), &out); !errors.Is(err, errDivergence) {
		t.Fatal(err, out.String())
	}
	var response struct{ Result replayReport }
	if err := json.Unmarshal(out.Bytes(), &response); err != nil {
		t.Fatal(err)
	}
	r := response.Result
	if r.Shrink == nil || r.Shrink.Attempts < 1 || r.Shrink.Artifact == "" || r.Shrink.Artifact == name {
		t.Fatal(out.String())
	}
	if b, err := os.ReadFile(name); err != nil || !bytes.Equal(b, original) {
		t.Fatal("changed original", err)
	}
	data, err := os.ReadFile(r.Shrink.Artifact)
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func TestShrinkCall(t *testing.T) {
	a := replayFixture(t)
	shrinkMutation(t)
	a.Records[0].Lean.Results = []string{"99"}
	a.Bounds = map[string]conform.Bounds{"input[0]": {Min: "1", Max: "200"}}
	name, err := saveMismatch(".", a)
	if err != nil {
		t.Fatal(err)
	}
	data := reducedFile(t, name, "-budget", "2")
	b, err := a.Plan.Decode(bytes.NewReader(data))
	if err != nil || b.Records[0].Case.Inputs[0] != "1" {
		t.Fatal(err, string(data))
	}
}

func TestShrinkTrace(t *testing.T) {
	shrinkMutation(t)
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	f, err := manifest.Load(dir)
	if err != nil {
		t.Fatal(err)
	}
	checks, err := verificationPlan(f, []string{"events"})
	if err != nil {
		t.Fatal(err)
	}
	var r traceReport
	pc := checks[0]
	r.Platform = pc.check.Platform
	r.Evidence.Generator = 1
	actions := []conform.Action{{Method: "Quota.Take", Args: []string{"3"}}, {Method: "Quota.Reset"}, {Method: "Quota.Take", Args: []string{"4"}}}
	opts := conform.Example{Initial: []string{"50"}, Actions: actions}.TraceOptions(nil)
	var runErr error
	err = withVerificationPlatform(r.Platform, func() { runErr = runTraceTarget(dir, pc, opts, &r) })
	if err != nil || runErr != nil || r.First == nil || r.First.Step != 3 {
		t.Fatal(err, runErr, r)
	}
	data := reducedFile(t, r.Artifact, "-budget", "2")
	var a conform.TraceArtifact
	if err := json.Unmarshal(data, &a); err != nil {
		t.Fatal(err)
	}
	if len(a.Prefix) != 2 || a.Prefix[0].Action.Method != "Quota.Reset" || a.Prefix[1].Step != 2 || a.Prefix[1].Path != r.First.Path {
		t.Fatal(string(data))
	}
	a.Prefix[1].Before = []string{"1"}
	name, err := saveMismatch(dir, a)
	if err != nil {
		t.Fatal(err)
	}
	if _, _, err := replayModule(dir, []string{name}); err == nil || !strings.Contains(err.Error(), "inconsistent") {
		t.Fatal(err)
	}
}

func TestShrinkRejectsFlaky(t *testing.T) {
	var r replayReport
	key := failureKey{"take", "status", core.Panicked, core.Returned}
	for _, bad := range []failureKey{key, {"take", "status", core.Returned, core.Panicked}, {"take", "result[0]", core.Panicked, core.Returned}} {
		err := r.minimize(".", plannedCheck{}, conform.Evidence{}, shrinkOptions{budget: 4}, conform.Example{}, key, "original", func(conform.Example) (failureKey, any, error) {
			value := "original"
			if bad == key {
				value = "flaky"
			}
			return bad, value, nil
		})
		if err == nil || !strings.Contains(err.Error(), "unstable") || r.Shrink.Artifact != "" {
			t.Fatal(err, r)
		}
	}
}

func TestShrinkAdmission(t *testing.T) {
	a := replayFixture(t)
	a.AdmissionSHA256 = digest([]byte("admission"))
	var opts shrinkOptions
	if err := opts.prepare(".", &a); err == nil {
		t.Fatal("ignored missing admission")
	}
	writeVerifyFixture(t, "Wrong.lean", "def admit (_ : List String) : Bool := true")
	opts.admit = "Wrong.lean"
	if err := opts.prepare(".", &a); err == nil || !strings.Contains(err.Error(), "digest") {
		t.Fatal(err)
	}
}

func TestShrinkPredicate(t *testing.T) {
	requireLeanForVerify(t)
	a := replayFixture(t)
	src := "def admit (xs : List String) : Bool := xs == [\"173\"]\n"
	writeVerifyFixture(t, "Admission.lean", src)
	a.AdmissionSHA256 = digest([]byte(src))
	opts := shrinkOptions{admit: "Admission.lean"}
	if err := opts.prepare(".", &a); err != nil {
		t.Fatal(err)
	}
	candidate := a.Records[0].Case
	candidate.Inputs = []string{"0"}
	if ok, err := opts.allowed(&a, candidate); err != nil || ok {
		t.Fatal(ok, err)
	}
}
