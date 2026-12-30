package main

import (
	"bytes"
	"os"
	"os/exec"
	"strings"
	"testing"
)

// The target strings-compare is about Go's own Go code for strings.Compare. The
// tests in its directory make that file again from this Go release, and compare it
// with the assembly.
func TestCompareSource(t *testing.T) {
	cmd := exec.Command("go", "test", "-count=1", "./internal/bytealg/compare")
	cmd.Dir = "../../stdlib"
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

// The rule of strings-compare has the result that Vergo trusts.
func TestCompareRule(t *testing.T) {
	var model bytes.Buffer
	if err := run([]string{"emit", "-profile", "auto", "-pkg", "internal/bytealg", "-func", "CompareString"}, &model); err != nil {
		t.Fatal(err)
	}
	const trusted = "if x0 < x1 then (-1) else (if x1 < x0 then 1 else 0)"
	if !strings.Contains(model.String(), "\n  ("+trusted+")\n") {
		t.Errorf("the model of CompareString is not %s:\n%s", trusted, &model)
	}
	rule, err := os.ReadFile("../../stdlib/internal/bytealg/compare/Compare.lean")
	if err != nil {
		t.Fatal(err)
	}
	if want := strings.NewReplacer("x0", "a", "x1", "b").Replace(trusted); !strings.Contains(string(rule), ".done ("+want+")") {
		t.Errorf("Compare.lean does not have %s", want)
	}
}
