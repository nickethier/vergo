package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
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
	moduleJSON(t, "no_module", "doctor")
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
	moduleJSON(t, "lean_unavailable", "doctor")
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
