package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

func TestValueMethodCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	root, err := filepath.Abs("../../examples/records")
	if err != nil {
		t.Fatal(err)
	}
	src, err := os.ReadFile(filepath.Join(root, "state.go"))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Chdir(t.TempDir())
	write := func(name, data string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/quota"))
	args := []string{"-profile", "auto", "-pkg", ".", "-func", "State.Step", "-contract", filepath.Join(root, "Step.lean"), "-proof", filepath.Join(root, "StepProof.lean")}
	write("state.go", string(src))
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		replayCheck(t, "model_proved", args...)
	}
	write("state.go", strings.Replace(string(src), "cost <= p.Limit", "cost < p.Limit", 1))
	bad := replayCheck(t, "unknown", args...)
	if !strings.Contains(bad.Diagnostics, "Proof.lean:") {
		t.Fatalf("unexpected error: %.500s", bad.Diagnostics)
	}
}
