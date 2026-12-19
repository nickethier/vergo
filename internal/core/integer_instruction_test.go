package core

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

func scalarTestPlan(t *testing.T, p *Program, path string) *renderPlan {
	t.Helper()
	mixed := mixedGraph(p)
	plan, err := planUnit(p, path, planPolicy{mixed: mixed, words: wordGraph(p), localWidths: needsSignedGraph(p, mixed, false)})
	if err != nil {
		t.Fatal(err)
	}
	return plan
}

// Generate the previous quotation with the same interface, and require
// extensional agreement on all binders, including inputs outside the probes.
// The executable program must be byte-identical in the two proofs.
func matrixCompatibility(t *testing.T, roots []*Program) {
	t.Helper()
	var batch strings.Builder
	batch.WriteString(interpreter + "\n" + integerSupport + "\n" + panicSupport + "\n")
	var claims, proofs []string
	for _, p := range roots {
		plan := scalarTestPlan(t, p, "")
		if !plan.layout.closedIntegers {
			continue
		}
		// Switch off the planned instructions only for the historical witness.
		plan.layout.closedIntegers = false
		old, v, err := emitUnit(plan)
		if err != nil {
			t.Fatal(err)
		}
		current, err := Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		before, cert, ok := strings.Cut(old, "-- Agreement certificate")
		execPart, _, _ := strings.Cut(current, "-- Agreement certificate")
		if !ok || !strings.HasSuffix(execPart, before) || !strings.Contains(current, "Vergo.Integer.") {
			t.Fatalf("%s: changed executable or missing quotation", p.Function)
		}
		current = strings.TrimPrefix(current, interpreter+"\n"+integerSupport+"\n")
		current = strings.TrimPrefix(current, panicSupport+"\n")
		fmt.Fprintf(&batch, "namespace %s\n%s\nnamespace Legacy\n%s\nend Legacy\n", p.Function, current, cert)
		args := strings.Join(v.names, " ")
		fmt.Fprintf(&batch, "def Same : Prop := ∀%s, Legacy.interpreted %s = interpreted %s\n", v.bind, args, args)
		fmt.Fprintf(&batch, "theorem same : Same := fun %s => (Legacy.validated %s).symm.trans (validated %s)\nend %s\n", args, args, args, p.Function)
		claims = append(claims, p.Function+".Same")
		proofs = append(proofs, p.Function+".same")
	}
	if len(claims) != 55 {
		t.Fatalf("got %d instruction roots, want 55", len(claims))
	}
	fmt.Fprintf(&batch, "theorem checked : %s := ⟨%s⟩\n#print axioms checked\n", strings.Join(claims, " ∧ "), strings.Join(proofs, ", "))
	if _, out, err := check.Run(batch.String()); err != nil {
		t.Fatalf("%v\n%.1800s", err, out)
	}
}

// Mutants are required to elaborate, change the native witness on only the
// quoted side, and fail specifically at the original agreement proof.
func TestIntegerInstructionMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean unavailable")
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			probes := []matrixProbe{
				{"Add", "int8", "int8", "int8", "return x+y", []matrixInput{{127, 1}}},
				{"Div", "int8", "int8", "int8", "return x/y", []matrixInput{{7, 2}}},
				{"Shift", "int8", "int32", "int8", "return x>>y", []matrixInput{{^uint64(1), 1}}},
				{"Discard", "int8", "int32", "int8", "_ = x<<y; return x", []matrixInput{{3, ^uint64(0)}}},
				{"Cast", "uint8", "int8", "int8", "return int8(x)", []matrixInput{{255, 0}}},
			}
			roots, lines := nativeMatrix(t, probes)
			// A common frontend error survives agreement. Only the native oracle
			// can reject this valid alternate IR, so require both observations.
			t.Run("frontend", func(t *testing.T) {
				sum := roots[0].Entry.Values[0]
				if sum.Op != "+" || lines[0] != "-128" {
					t.Fatal("unexpected native addition fixture")
				}
				sum.Op = "-"
				defer func() { sum.Op = "+" }()
				model, err := Render(roots[0], "auto")
				if err != nil {
					t.Fatal(err)
				}
				const wrong = "\n#guard implementation 127 1 == 126\n#guard interpreted 127 1 == 126\n"
				const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
				if _, out, err := check.Run(model + wrong + audit); err != nil {
					t.Fatalf("alternate IR: %v %.850s", err, out)
				}
				if _, out, err := check.Run(model + "\nexample : interpreted 127 1 = " + lines[0] + " := by decide\n" + audit); err == nil || !strings.Contains(out, "tactic 'decide' proved that the proposition") {
					t.Fatalf("expected native rejection: %v %.850s", err, out)
				}
			})

			for _, tc := range []struct {
				name                  string
				index                 int
				before, after, mutant string
			}{
				{"width", 0, ".add (.signed 8)", ".add (.signed 16)", "128"},
				{"opcode", 1, ".divide (.signed 8)", ".remainder (.signed 8)", ".done 1"},
				{"operand", 1, "(.val x) (.val y)", "(.val y) (.val x)", ".done 0"},
				{"signedness", 2, "=> x >>> n", "=> (BitVec.ofInt w x >>> n).toInt", ".done 127"},
				{"guard", 3, "Vergo.Integer.shiftCount 32 y", "Vergo.Integer.shiftCount 32 x", ".done 3"},
				{"conversion", 4, "(.unsigned 8) (.signed 8)", "(.unsigned 8) (.signed 16)", "255"},
			} {
				t.Run(tc.name, func(t *testing.T) {
					i := tc.index
					model, abi, err := RenderWithInterface(roots[i], "auto")
					if err != nil {
						t.Fatal(err)
					}
					probe, in := probes[i], probes[i].inputs[0]
					native := lines[i]
					matrixIR(t, roots[i], in, native)
					if native == "panic" {
						native = ".panic"
					} else if abi.Adapter == "panic-outcome" {
						native = ".done (" + native + ")"
					}
					input := fmt.Sprintf("(%s) (%s)", matrixLiteral(in.x, probe.x), matrixLiteral(in.y, probe.y))
					original, proof, ok := strings.Cut(model, "def Agreement : Prop")
					if !ok || native == tc.mutant || !strings.Contains(original, tc.before) {
						t.Fatal("mutation site absent")
					}
					mutated := strings.Replace(original, tc.before, tc.after, 1)
					witness := func(want string) string {
						return fmt.Sprintf("\n#guard implementation %s == %s\n#guard interpreted %s == %s\n", input, native, input, want)
					}
					const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
					if _, out, err := check.Run(model + witness(native) + audit); err != nil {
						t.Fatalf("original: %v %.850s", err, out)
					}
					if _, out, err := check.Run(mutated + witness(tc.mutant) + "\ntheorem checked : True := trivial\n#print axioms checked\n"); err != nil {
						t.Fatalf("witness: %v %.850s", err, out)
					}
					if _, out, err := check.Run(mutated + "def Agreement : Prop" + proof + audit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
						t.Fatalf("agreement: %v %.850s", err, out)
					}
				})
			}
		})
	}
}

// Both helpers of Mixed sit two levels down. Divide needs a guard and
// panic support. The old rendering used no instruction data under callers.
// Compare those quotations for every input, including a zero divisor.
func TestIntegerHelperCompatibility(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, tc := range []struct {
				dir, name, instruction string
				count                  int
			}{
				{"./testdata/frames", "Mixed", "Vergo.Integer.arithmetic .add ", 2},
				{"../../testdata/conformance/m20_closures", "Divide", "Vergo.Integer.divisor ", 1},
				{"../../testdata/conformance/m20_closures", "Ascending3", "", 0},
			} {
				p, err := Load(tc.dir, ".", tc.name)
				if err != nil {
					t.Fatal(err)
				}
				model, err := Render(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				if tc.count == 0 {
					if strings.Contains(model, integerSupport) {
						t.Fatalf("%s: unused integer support", tc.name)
					}
					continue
				}
				if strings.Count(model, integerSupport) != 1 || strings.Count(model, tc.instruction) != tc.count {
					t.Fatalf("%s: missing or duplicated helper instructions or support", tc.name)
				}
				CheckLegacyHelper(t, p, model)
			}
		})
	}
}

// CheckLegacyHelper reconstructs the pre-migration scalar helper model for
// digest checks and proves agreement with its replacement on all inputs.
func CheckLegacyHelper(t *testing.T, p *Program, model string) string {
	t.Helper()
	legacy := scalarTestPlan(t, p, "")
	var disable func(*renderPlan)
	disable = func(plan *renderPlan) {
		plan.layout.closedIntegers = false
		plan.support &^= supportInteger
		for _, child := range plan.children {
			disable(child)
		}
	}
	disable(legacy)
	old, v, err := emitUnit(legacy)
	if err != nil || strings.Contains(old, "Vergo.Integer.") {
		t.Fatalf("%s: invalid historical control: %v", p.Function, err)
	}
	args := strings.Join(v.names, " ")
	claim := fmt.Sprintf(`
namespace Legacy
%s
end Legacy
theorem checked%s : Legacy.interpreted %s = interpreted %s :=
 (Legacy.validated %s).symm.trans (validated %s)
#print axioms checked
`, old, v.bind, args, args, args, args)
	if _, err := exec.LookPath("lean"); err == nil {
		if _, out, err := check.Run(model + claim); err != nil {
			t.Fatalf("%s: %v\n%.1800s", p.Function, err, out)
		}
	}
	return interpreterFor(legacy) + "\n" + old
}
