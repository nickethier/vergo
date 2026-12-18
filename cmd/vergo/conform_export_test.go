package main

import (
	"bytes"
	"encoding/json"
	"go/format"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/manifest"
)

// Perturb the real Lean driver so that strict replay can reproduce a
// discrepancy without editing the artifact, the model or the Go sources.
func TestExportStandaloneRegression(t *testing.T) {
	savedPath := os.Getenv("PATH")
	shrinkMutation(t)
	root := t.TempDir()
	if err := os.CopyFS(root, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", runtime.GOOS)
	t.Setenv("GOARCH", runtime.GOARCH)
	f, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	plan, err := verificationPlan(f, []string{"take", "events"})
	if err != nil || len(plan) != 2 {
		t.Fatal(err, plan)
	}
	var call sampleReport
	if err := sampleTarget(root, plan[0], conform.GenerateOptions{Samples: 1, Seed: 42}, &call); err != nil || call.First == nil || call.Artifact == "" {
		t.Fatal(err, call)
	}
	trace := traceReport{Platform: plan[1].check.Platform, Evidence: conform.Evidence{Generator: conform.TraceGeneratorVersion}}
	x := conform.Example{Initial: []string{"50"}, Actions: []conform.Action{
		{Method: "Quota.Reset"},
		{Method: "Quota.Take", Args: []string{"4"}},
	}}
	if err := runTraceTarget(root, plan[1], x.TraceOptions(nil), &trace); err != nil || trace.First == nil || trace.First.Step != 2 || trace.Artifact == "" {
		t.Fatal(err, trace)
	}

	if _, _, err := exportModule(root, []string{"-out", "implicit_test.go", call.Artifact}); err == nil {
		t.Fatal("exported a mismatch without an expectation choice")
	}
	if _, err := os.Lstat("implicit_test.go"); !os.IsNotExist(err) {
		t.Fatal("unexpected implicit export", err)
	}
	for _, tc := range []struct{ name, artifact, expect string }{
		{"call_lean", call.Artifact, "lean"},
		{"call_go", call.Artifact, "go"},
		{"trace_lean", trace.Artifact, "lean"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			name := tc.name + "_test.go"
			args := []string{"-expect", tc.expect, "-out", name, tc.artifact}
			var out bytes.Buffer
			if err := run(append([]string{"export", "--json"}, args...), &out); err != nil || !json.Valid(out.Bytes()) {
				t.Fatal(err, out.String())
			}
			t.Cleanup(func() {
				if err := os.Remove(name); err != nil {
					t.Error(err)
				}
			})
			src, err := os.ReadFile(name)
			if err != nil {
				t.Fatal(err)
			}
			artifact, err := os.ReadFile(tc.artifact)
			var response struct{ Result map[string]string }
			if err != nil || json.Unmarshal(out.Bytes(), &response) != nil || response.Result["expect"] != tc.expect || response.Result["artifact_sha256"] != digest(artifact) || !bytes.Contains(src, []byte(digest(artifact))) {
				t.Fatalf("missing source or artifact provenance: %v\n%s", err, src)
			}
			if formatted, err := format.Source(src); err != nil || !bytes.Equal(src, formatted) {
				t.Fatalf("invalid or unformatted source: %v\n%s", err, src)
			}
			if tc.name == "call_lean" {
				writeVerifyFixture(t, name, "// retained user edits\n"+string(src))
				if _, _, err := exportModule(root, args); err == nil {
					t.Fatal("overwrote existing test")
				}
				if b, err := os.ReadFile(name); err != nil || string(b) != "// retained user edits\n"+string(src) {
					t.Fatal("lost existing changes", err)
				}
			}
			checkStandaloneExport(t, name, src, tc.expect, tc.artifact == trace.Artifact)
		})
	}
	// With the mutation gone, neither saved discrepancy reproduces.
	t.Setenv("PATH", savedPath)
	for _, file := range []string{call.Artifact, trace.Artifact} {
		if _, _, err := exportModule(root, []string{"-expect", "go", "-out", "stale_test.go", file}); err == nil {
			t.Fatal("exported a non-reproducing failure", file)
		}
		if _, err := os.Lstat("stale_test.go"); !os.IsNotExist(err) {
			t.Fatal("wrote test for non-reproducing artifact", err)
		}
	}
}

func checkStandaloneExport(t *testing.T, name string, src []byte, expect string, trace bool) {
	t.Helper()
	// Give the generated test a Go-only module without vergo.yaml, Lean
	// sources, artifacts, the runner wrapper or external dependencies.
	dir := t.TempDir()
	goPath, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", filepath.Dir(goPath))
	t.Setenv("GOPROXY", "off")
	t.Setenv("CGO_ENABLED", "0")
	writeVerifyFixture(t, filepath.Join(dir, "go.mod"), "module example.org/standalone\n\ngo 1.25.0\n")
	writeVerifyFixture(t, filepath.Join(dir, name), string(src))
	original, err := os.ReadFile("quota.go")
	if err != nil {
		t.Fatal(err)
	}
	// The mutated Lean driver changes only the returned quota to 99.
	changed := strings.Replace(string(original), "if n > q.Remaining {", "if q.Remaining <= 1 { return Quota{Remaining:99}, n==0 }; if n > q.Remaining {", 1)
	check := func(code string, pass bool) {
		t.Helper()
		writeVerifyFixture(t, filepath.Join(dir, "quota.go"), code)
		cmd := exec.Command(goPath, "test", "-v", "-count=1", ".")
		cmd.Dir = dir
		out, err := cmd.CombinedOutput()
		if pass {
			if err != nil || !bytes.Contains(out, []byte("--- PASS: Test")) {
				t.Fatalf("expected passing regression: %v\n%s\n%s", err, out, src)
			}
		} else if err == nil || !bytes.Contains(out, []byte("--- FAIL: Test")) {
			t.Fatalf("expected a failing assertion: %v\n%s\n%s", err, out, src)
		}
	}
	check(string(original), expect == "go")
	check(changed, expect == "lean")
	if trace {
		// A passing final result alone must not hide a broken setup step.
		check(strings.Replace(changed, "return Quota{}", "return Quota{Remaining:1}", 1), false)
	}
}

func TestExportPreflight(t *testing.T) {
	for name, want := range map[string]bool{"case_test.go": true, "ticket_linux_386_test.go": true, "ticket_amd64_test.go": false, ".case_test.go": false, "_hidden_test.go": false} {
		if matchesTestFile(name, "linux/386") != want {
			t.Errorf("unexpected file selection for %q", name)
		}
	}
	root := t.TempDir()
	t.Chdir(root)
	writeVerifyFixture(t, "relation.json", `{"kind":"machine-oracle-trace","version":1,"plans":[{"target":"events","platform":"linux/amd64"}]}`)
	for _, source := range []string{"lean", "go"} {
		_, _, err := exportModule(root, []string{"-expect", source, "-out", "relation_test.go", "relation.json"})
		if err == nil || !strings.Contains(err.Error(), "invalid replay kind") {
			t.Fatalf("expected rejection of relational evidence, got %v", err)
		}
	}
}
