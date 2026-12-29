package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func moduleJSON(t *testing.T, code string, args ...string) json.RawMessage {
	t.Helper()
	var b bytes.Buffer
	args = append(args, "--json")
	if args[0] == "verify" || args[0] == "status" {
		args = append(args, "--full")
	}
	err := run(args, &b)
	var r struct {
		Version         int
		Command, Status string
		Result          json.RawMessage
		Error           *moduleFailure
	}
	if e := json.Unmarshal(b.Bytes(), &r); e != nil || r.Version != 1 || r.Command != args[0] {
		t.Fatalf("%s %v: %v %s", args[0], err, e, b.String())
	}
	if code == "" {
		if err != nil || r.Status != "ok" || r.Error != nil {
			t.Fatalf("%v: %v %.1200s", args, err, b.String())
		}
	} else if err == nil || r.Status != "error" || r.Error == nil || r.Error.Code != code {
		t.Fatalf("%v: %v %.500s", args, err, b.String())
	}
	return r.Result
}

func TestModuleSetup(t *testing.T) {
	root := t.TempDir()
	t.Chdir(root)
	t.Setenv("GOWORK", "off")
	moduleJSON(t, "no_module", "init")
	if err := os.WriteFile("go.mod", []byte("module example.org/demo\n\ngo 1.25.0\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir("sub", 0755); err != nil {
		t.Fatal(err)
	}
	t.Chdir(filepath.Join(root, "sub"))
	moduleJSON(t, "", "init")
	moduleJSON(t, "already_initialized", "init")
	if b, err := os.ReadFile("../vergo.yaml"); err != nil || string(b) != "version: 1\ntargets: []\n" {
		t.Fatal(err, string(b))
	}
	t.Setenv("PATH", filepath.Join(runtime.GOROOT(), "bin"))
	if raw := moduleJSON(t, "", "doctor"); !strings.Contains(string(raw), `"lean":"unavailable"`) || !strings.Contains(string(raw), `"lean_error":"Lean 4.22.0 is not installed`) {
		t.Fatalf("%s", raw)
	}
	moduleJSON(t, "lean_unavailable", "doctor", "-require-lean")
	moduleJSON(t, "invalid_arguments", "doctor", "extra")
	// The tools can be checked outside a module.
	t.Chdir(t.TempDir())
	var out bytes.Buffer
	if err := run([]string{"doctor"}, &out); err != nil || !strings.Contains(out.String(), "Only proofs need it") || !strings.Contains(out.String(), "Module   none here. Run vergo doctor inside a Go module") {
		t.Fatal(err, out.String())
	}
}

// A version manager can put a lean on PATH that only prints what is missing.
func TestDoctorBrokenLean(t *testing.T) {
	bin := t.TempDir()
	const shim = "#!/bin/sh\necho 'No version is set for command lean' >&2\nexit 126\n"
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(shim), 0755); err != nil {
		t.Fatal(err)
	}
	t.Chdir("../../testdata/module")
	t.Setenv("GOWORK", "off")
	t.Setenv("PATH", bin+string(filepath.ListSeparator)+os.Getenv("PATH"))
	var out bytes.Buffer
	if err := run([]string{"doctor"}, &out); err != nil || !strings.Contains(out.String(), "No version is set for command lean") {
		t.Errorf("%v\n%s", err, &out)
	}
	err := run([]string{"doctor", "-require-lean"}, io.Discard)
	if err == nil {
		t.Fatal("doctor accepts a lean that does not run")
	}
	for _, part := range []string{filepath.Join(bin, "lean"), "exit status 126", "No version is set for command lean", "Run vergo setup"} {
		if !strings.Contains(err.Error(), part) {
			t.Errorf("%q lacks %q", err, part)
		}
	}
	if strings.Contains(err.Error(), "vergo doctor") {
		t.Errorf("doctor recommends itself: %v", err)
	}
}

func TestModuleQuota(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("../../testdata/module")); err != nil {
		t.Fatal(err)
	}
	t.Chdir(dir)
	t.Setenv("GOWORK", "off")
	moduleJSON(t, "", "doctor")
	for _, cmd := range []string{"verify", "status"} {
		raw := moduleJSON(t, "", cmd)
		var report verificationReport
		if err := json.Unmarshal(raw, &report); err != nil || report.Required != 2 || report.Completed != 2 || report.Passed != 2 || len(report.Checks) != 2 {
			t.Fatalf("%v %.500s", err, raw)
		}
	}
}
