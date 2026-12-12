package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestAutoCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	source, err := filepath.Abs("../../examples/automatic")
	if err != nil {
		t.Fatal(err)
	}
	source += "/"
	t.Chdir(dir)
	data, err := os.ReadFile(source + "join.go")
	if err != nil {
		t.Fatal(err)
	}
	write := func(name, contents string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.org/automatic\n\ngo 1.26.12\n")
	check := func(src, status string) report {
		t.Helper()
		write("join.go", src)
		return replayCheck(t, status, "-profile", "auto", "-pkg", ".", "-func", "Join", "-contract", source+"Join.lean", "-proof", source+"JoinProof.lean")
	}
	first := check(string(data), "model_proved")
	renamed := strings.ReplaceAll(string(data), "Pair", "Combine")
	second := check(renamed, "model_proved")
	if first.Translation != "ir_model_agreement" || first.IR == second.IR || first.Certificate != second.Certificate {
		t.Fatal("expected new IR and stable agreement certificate", first, second)
	}
	bad := check(strings.Replace(renamed, "Combine(y, x)", "Combine(x, y)", 1), "unknown")
	if !strings.Contains(bad.Diagnostics, "error:") {
		t.Fatal(bad)
	}
}
