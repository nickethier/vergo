package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestDemo(t *testing.T) {
	readme, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	// The demo starts outside a module, and ignores the user's workspace.
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", filepath.Join(t.TempDir(), "missing.work"))
	t.Setenv("GOFLAGS", "-mod=vendor")
	want := "passed"
	if _, err := exec.LookPath("lean"); err == nil {
		want = "proved"
	}
	var out bytes.Buffer
	if err := run([]string{"demo"}, &out); err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{"broken  RuleCanRefund(", "amount is the largest uint64", want + "  RuleCanRefund"} {
		if !strings.Contains(out.String(), part) {
			t.Errorf("missing %q in\n%s", part, &out)
		}
	}
	if os.Getenv("GOFLAGS") != "-mod=vendor" {
		t.Error("the demo changed GOFLAGS")
	}
	var report demoReport
	if err := json.Unmarshal(moduleJSON(t, "", "demo", "-dir", "a/pay"), &report); err != nil {
		t.Fatal(err)
	}
	if report.Fixed != want || !strings.Contains(string(readme), "\n"+report.Broken+"\n") || !strings.Contains(string(readme), demoFix) {
		t.Errorf("the README does not match the demo: %+v", report)
	}
	if code, err := os.ReadFile("a/pay/pay.go"); err != nil || string(code) != demoCode {
		t.Errorf("kept code: %v\n%s", err, code)
	}
	moduleJSON(t, "demo_failed", "demo", "-dir", "a/pay")
	moduleJSON(t, "invalid_arguments", "demo", "extra")
	if left, _ := filepath.Glob(filepath.Join(os.TempDir(), "vergo-demo-*")); len(left) != 0 {
		t.Errorf("left behind %v", left)
	}
}
