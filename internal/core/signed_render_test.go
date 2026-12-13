package core_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestSignedWideningAgreement(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	files := map[string]string{
		"go.mod": "module signed\n\ngo 1.26\n",
		"signed.go": `package signed
func pair(r rune) (int64, int) { return int64(r), int(r) }
func ordered(r rune, n int) (int64, bool) {
	wide, machine := pair(r)
	return wide, wide < int64(n) && machine < 0 && r >= -2147483648
}

`,
	}
	for path, src := range files {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			model, err := core.Render(evalLoad(t, dir, ".", "ordered"), "auto")
			if err != nil {
				t.Fatal(err)
			}
			const audit = `
example : implementation (-2147483648) (-1) = (-2147483648, true) := by decide
example : implementation (-1) (-1) = (-1, false) := by decide
example : implementation 2147483647 0 = (2147483647, false) := by decide
theorem checked : Agreement := validated
#print axioms checked
`
			if _, output, err := check.Run(model + audit); err != nil {
				t.Fatalf("%v\n%s", err, output)
			}

			// Replace only the executable widening with zero extension. Check the
			// mutant's typing separately from its disagreement with the quote.
			model, err = core.Render(evalLoad(t, dir, ".", "pair"), "auto")
			if err != nil {
				t.Fatal(err)
			}
			start := strings.Index(model, "def implementation")
			if start < 0 {
				t.Fatal("missing first implementation")
			}
			line := strings.IndexByte(model[start:], '\n')
			if line < 0 {
				t.Fatal("missing implementation body")
			}
			start += line + 1
			end := strings.Index(model[start:], "-- Agreement certificate")
			if end < 0 {
				t.Fatal("missing agreement")
			}
			end += start
			before := "(x : Int)"
			implementation := model[start:end]
			if !strings.Contains(implementation, before) {
				t.Fatalf("missing widening:\n%s", implementation)
			}
			altered := model[:start] + strings.Replace(implementation, before, "(x % 4294967296 : Int)", 1)
			const checkTrue = "\ntheorem checked : True := trivial\n#print axioms checked\n"
			if _, output, err := check.Run(altered + checkTrue); err != nil {
				t.Fatalf("ill-typed mutation: %v\n%s", err, output)
			}
			if _, output, err := check.Run(altered + model[end:] + "\ntheorem checked : Agreement := validated\n#print axioms checked\n"); err == nil || !strings.Contains(output, "error:") {
				t.Fatalf("expected widening mutation to break agreement: %v\n%s", err, output)
			}
		})
	}
}

func TestSignedDivisionOverflow(t *testing.T) {
	x := &core.Expr{Op: "arg", Type: "int"}
	minusOne := &core.Expr{Op: "const", Type: "int", Value: "-1"}
	minusTwo := &core.Expr{Op: "const", Type: "int", Value: "-2"}
	otherInt := &core.Expr{Op: "arg", Type: "int", ID: 1}
	zero := &core.Expr{Op: "const", Type: "int", Value: "0"}
	for _, bits := range []int{32, 64} {
		for _, tc := range []struct {
			inputs      []string
			denominator *core.Expr
			rejected    bool
		}{
			{[]string{"int"}, minusOne, true},
			{[]string{"int", "uint"}, minusOne, true},
			{[]string{"int", "int", "uint"}, otherInt, true},
			{[]string{"int", "uint"}, minusTwo, false},
		} {
			division := &core.Expr{Op: "/", Type: "int", Args: []*core.Expr{x, tc.denominator}}
			positive := &core.Expr{Op: ">", Type: "bool", Args: []*core.Expr{division, zero}}
			p := &core.Program{
				Version: 1,
				Bits:    bits,
				Inputs:  tc.inputs,
				Results: []string{"bool"},
				Entry:   &core.Node{Kind: "return", Checks: []*core.Expr{division}, Values: []*core.Expr{positive}},
			}
			if err := core.Validate(p); err != nil {
				t.Fatal(err)
			}
			if _, err := core.Render(p, "auto"); (err != nil) != tc.rejected {
				t.Fatalf("int%d %v division with %+v: %v", bits, tc.inputs, tc.denominator, err)
			}
		}
	}
}
