package core_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestSignedWideningAgreement(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	files := map[string]string{
		"go.mod": testutil.GoMod("signed"),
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
		}{
			{[]string{"int"}, minusOne},
			{[]string{"int", "uint"}, minusOne},
			{[]string{"int", "int", "uint"}, otherInt},
			{[]string{"int", "uint"}, minusTwo},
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
			if _, err := core.Render(p, "auto"); err != nil {
				t.Fatalf("int%d %v division with %+v: %v", bits, tc.inputs, tc.denominator, err)
			}
		}
	}
}

// A machine int can occur at the public boundary or only as a temporary.
// Neither case should inherit the Nat index adapter used by search loops.
func TestMachineIntComposition(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for file, src := range map[string]string{
		"go.mod": testutil.GoMod("machine"),
		"machine.go": `package machine
func Next(x int) int { return x + 1 }
func Mask(xs []byte, x int) int { return ((x+1)*3-1) & -2 }
func Negative(x uint64) bool { return (int(x) + 1) < 0 }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, target := range []struct{ arch, max, min, negative32 string }{
		{"386", "2147483647", "(-2147483648)", "true"},
		{"amd64", "9223372036854775807", "(-9223372036854775808)", "false"},
	} {
		t.Run(target.arch, func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			for _, tc := range []struct{ name, result, probe string }{
				{"Next", "Int", " " + target.max + " = " + target.min},
				{"Mask", "Int", " [] " + target.max + " = (" + target.max + " - 1)"},
				{"Negative", "Bool", " 2147483647 = " + target.negative32},
			} {
				model, abi, err := core.RenderWithInterface(evalLoad(t, dir, ".", tc.name), "auto")
				if err != nil {
					t.Fatal(err)
				}
				if abi.LeanResult != tc.result || abi.MayPanic || abi.MayReject {
					t.Fatalf("%s: %+v", tc.name, abi)
				}
				// Published machine proofs rewrite increments before reducing
				// the surrounding BitVec cast. Numeric examples miss a swap.
				if tc.name == "Mask" {
					implementation, _, _ := strings.Cut(model, "-- Agreement certificate")
					if !strings.Contains(implementation, "("+abi.Binders[1].Name+" + 1)") {
						t.Fatal("machine increment changed operand order")
					}
				}
				if _, err := exec.LookPath("lean"); err != nil {
					continue
				}
				for _, fn := range []string{"implementation", "interpreted"} {
					model += "\nexample : " + fn + tc.probe + " := by decide\n"
				}
				if _, out, err := check.Run(model + signedAgreementAudit); err != nil {
					t.Fatalf("%s: %v\n%.1200s", tc.name, err, out)
				}
			}
		})
	}
}
