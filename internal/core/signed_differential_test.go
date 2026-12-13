package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const signedFixture = "../../testdata/signed"

type signedObservation struct {
	Function string
	Args     []int64
	Flag     uint64
	Want     []int64
}

func nativeSignedObservations(t *testing.T, bits int) []signedObservation {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeOracle$", "-v", ".")
	cmd.Dir = signedFixture
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native Go oracle: %v\n%s", err, raw)
	}
	prefix := []byte(fmt.Sprintf("oracle/%d/: ", bits))
	for _, line := range bytes.Split(raw, []byte("\n")) {
		if data, ok := bytes.CutPrefix(line, prefix); ok {
			var observations []signedObservation
			if err := json.Unmarshal(data, &observations); err != nil || len(observations) == 0 {
				t.Fatalf("native Go oracle: %v (%d observations)", err, len(observations))
			}
			return observations
		}
	}
	t.Fatalf("missing oracle output for %d-bit target:\n%.500s", bits, raw)
	return nil
}

func signedProbe(t *testing.T, observation signedObservation, p *core.Program) ([]core.Value, string, string) {
	t.Helper()
	args := make([]core.Value, len(observation.Args))
	literals := make([]string, len(observation.Args))
	for i, v := range observation.Args {
		args[i].Word = uint64(v)
		literals[i] = fmt.Sprintf("(%d)", v)
	}
	switch observation.Function {
	case "Counts.AllPassed":
		args = []core.Value{{Fields: args}}
		literals = []string{"⟨" + strings.Join(literals, ", ") + "⟩"}
	case "MatrixTuple":
		args = append(args, core.Value{Word: observation.Flag})
		literals = append(literals, fmt.Sprint(observation.Flag))
	}
	values := make([]string, len(observation.Want))
	for i, v := range observation.Want {
		if p.Results[i] == "bool" {
			values[i] = fmt.Sprint(v == 1)
		} else {
			values[i] = fmt.Sprintf("(%d)", v)
		}
	}
	want := strings.Join(values, ", ")
	if len(values) > 1 {
		want = "(" + want + ")"
	}
	return args, strings.Join(literals, " "), want
}

// Native Go executes the actual target binary. Its results drive independent
// checks of the IR evaluator, executable Lean, and the quoted Lean interpreter.
func TestSignedDifferential(t *testing.T) {
	_, leanErr := exec.LookPath("lean")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, platform := range []struct {
		arch string
		bits int
	}{{"amd64", 64}, {"386", 32}} {
		t.Run(platform.arch, func(t *testing.T) {
			t.Setenv("GOARCH", platform.arch)
			observations := nativeSignedObservations(t, platform.bits)
			for _, target := range []struct{ pkg, fn string }{
				{".", "matrixPassed"}, {".", "Counts.AllPassed"}, {".", "MatrixViaHelper"},
				{".", "MatrixTuple"}, {".", "Widen"}, {".", "WidenValues"},
				{"unicode/utf8", "ValidRune"}, {"unicode/utf16", "IsSurrogate"},
			} {
				t.Run(target.fn, func(t *testing.T) {
					p := evalLoad(t, signedFixture, target.pkg, target.fn)
					if p.Bits != platform.bits {
						t.Fatalf("expected target width %d, got %d", platform.bits, p.Bits)
					}
					var probes strings.Builder
					for _, observation := range observations {
						if observation.Function != target.fn {
							continue
						}
						args, leanArgs, want := signedProbe(t, observation, p)
						words := make([]uint64, len(observation.Want))
						for i, v := range observation.Want {
							words[i] = uint64(v)
						}
						checkEval(t, p, args, nil, words...)
						for _, impl := range []string{"implementation", "interpreted"} {
							fmt.Fprintf(&probes, "\nexample : %s %s = %s := by decide\n", impl, leanArgs, want)
						}
					}
					if probes.Len() == 0 {
						t.Fatal("native oracle returned no cases for target")
					}
					if leanErr != nil {
						t.Skip("Lean required for executable and quoted probes")
					}
					model, err := core.Render(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if _, out, err := check.Run(model + probes.String() + signedAgreementAudit); err != nil {
						t.Fatalf("%v\n%.4000s", err, out)
					}
				})
			}
		})
	}
}

const signedAgreementAudit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"

// Keep the original IR and quoted program for each executable mutation.
// Check that a concrete witness changes before asking Lean to reject agreement.
func TestSignedTranslationMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, tc := range []struct {
				name, fn, before, after string
				args, native, mutant    string
			}{
				{"guard", "matrixPassed", "if x > 0 then", "if x ≥ 0 then", "0 0 0", "false", "true"},
				{"comparison", "Widen", "(x : Int) < c", "(x : Int) ≤ c", "1 1 1", "(false, true, true)", "(true, true, true)"},
				{"sign-extension", "WidenValues", "((x : Int),", "((x % 4294967296), ", "(-1) (-1) (-1)", "(-1, -1, -1, -1)", "(4294967295, -1, -1, -1)"},
			} {
				t.Run(tc.name, func(t *testing.T) {
					model, err := core.Render(evalLoad(t, signedFixture, ".", tc.fn), "auto")
					if err != nil {
						t.Fatal(err)
					}
					cut := strings.LastIndex(model, "-- Agreement certificate")
					if cut < 0 || strings.Count(model[:cut], tc.before) != 1 {
						t.Fatalf("expected one executable mutation site for %q\n%s", tc.before, model[max(0, cut-600):])
					}
					executable := strings.Replace(model[:cut], tc.before, tc.after, 1)
					probe := func(impl, want string) string {
						return fmt.Sprintf("\nexample : %s %s = %s := by decide\n", impl, tc.args, want)
					}
					if _, out, err := check.Run(model + probe("implementation", tc.native) + probe("interpreted", tc.native) + signedAgreementAudit); err != nil {
						t.Fatalf("original model: %v\n%.1500s", err, out)
					}
					typeAudit := "\ntheorem checked : True := trivial\n#print axioms checked\n"
					if _, out, err := check.Run(executable + probe("implementation", tc.mutant) + typeAudit); err != nil {
						t.Fatalf("mutant witness: %v\n%.1500s", err, out)
					}
					if _, out, err := check.Run(executable + model[cut:] + probe("interpreted", tc.native) + signedAgreementAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
						t.Fatalf("expected failed agreement by reflexivity: %v\n%.1500s", err, out)
					}
					if tc.name == "guard" {
						quoted := strings.Replace(model[cut:], ".branch (x > 0)", ".branch (x ≥ 0)", 1)
						if quoted == model[cut:] {
							t.Fatal("missing quoted guard mutation site")
						}
						shared := executable + quoted
						if _, out, err := check.Run(shared + probe("interpreted", tc.mutant) + signedAgreementAudit); err != nil {
							t.Fatalf("shared mutation should preserve agreement: %v\n%.1500s", err, out)
						}
						if _, out, err := check.Run(shared + probe("implementation", tc.native) + signedAgreementAudit); err == nil || !strings.Contains(out, "tactic 'decide' proved that the proposition") {
							t.Fatalf("expected shared mutation to fail the native witness: %v\n%.1500s", err, out)
						}
					}
				})
			}
		})
	}
}
