//go:build stdlib

package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

type unicodeTarget struct {
	pkg, file, function         string
	original, rewrite, mutation string
	witness                     rune
}

func TestStdlibUnicodeProofs(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	examples, err := filepath.Abs("../../stdlib")
	if err != nil {
		t.Fatal(err)
	}
	targets := []unicodeTarget{
		{
			pkg: "unicode/utf8", file: "utf8.go", function: "ValidRune",
			original: "0 <= r && r < surrogateMin",
			rewrite:  "r < surrogateMin && r >= 0",
			mutation: "0 <= r && r <= surrogateMin",
			witness:  0xD800,
		},
		{
			pkg: "unicode/utf16", file: "utf16.go", function: "IsSurrogate",
			original: "surr1 <= r && r < surr3",
			rewrite:  "r < surr3 && r >= surr1",
			mutation: "surr1 < r && r < surr3",
			witness:  0xD800,
		},
	}
	inputs := []rune{
		math.MinInt32, -2, -1, 0, 1, 0xD7FF, 0xD800, 0xD801,
		0xDBFF, 0xDC00, 0xDFFE, 0xDFFF, 0xE000, 0xFFFD,
		0xFFFF, 0x10000, 0x10FFFE, 0x10FFFF, 0x110000, math.MaxInt32,
	}
	random := rand.New(rand.NewPCG(6, 2026))
	for range 16 {
		inputs = append(inputs,
			rune(random.Uint32()), rune(random.Uint32N(0x110000)),
			0xD800+rune(random.Uint32N(0x800)))
	}

	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	writeUnicodeOracle(t, targets, inputs)
	for _, arch := range []struct {
		name string
		bits int
	}{{"386", 32}, {"amd64", 64}} {
		t.Run(arch.name, func(t *testing.T) {
			t.Setenv("GOARCH", arch.name)
			native := unicodeNativeResults(t, targets, len(inputs))
			for i, target := range targets {
				t.Run(target.function, func(t *testing.T) {
					for j, variant := range []string{"stdlib", "rewrite", "mutation"} {
						t.Run(variant, func(t *testing.T) {
							pkg := target.pkg
							if variant != "stdlib" {
								pkg = unicodeCopyPackage(target, variant)
							}
							args := []string{"-profile", "auto", "-pkg", pkg, "-func", target.function}
							checkUnicodeProof(t, args, filepath.Join(examples, target.pkg), target.function, arch.bits, variant == "mutation")
							if variant == "mutation" {
								witness := -1
								for k, r := range inputs {
									if r == target.witness {
										witness = k
										break
									}
								}
								if witness < 0 || native[i][j][witness] == native[i][0][witness] {
									t.Fatalf("native regression missing at U+%04X", target.witness)
								}
								t.Logf("native witness U+%04X: original=%t mutated=%t", target.witness,
									native[i][0][witness], native[i][j][witness])
							}
							for k, r := range inputs {
								if variant == "rewrite" && native[i][j][k] != native[i][0][k] {
									t.Errorf("rewrite changed native result at rune %d", r)
								}
							}

							model := checkUnicodeModels(t, args, inputs, native[i][j])
							if variant == "stdlib" && target.function == "IsSurrogate" {
								checkUnicodeTranslationMutation(t, model, target.witness)
							}
						})
					}
				})
			}
		})
	}
}

const unicodeModule = "example.com/unicodecheck"

func unicodeCopyPackage(target unicodeTarget, variant string) string {
	return unicodeModule + "/" + filepath.Base(target.pkg) + variant
}

func writeUnicodeOracle(t *testing.T, targets []unicodeTarget, inputs []rune) {
	t.Helper()
	write := func(name, data string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(name), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(name, []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}

	write("go.mod", testutil.GoMod(unicodeModule))
	var driver, calls strings.Builder
	driver.WriteString("package main\nimport (\n\"fmt\"\n")
	for _, target := range targets {
		base := filepath.Base(target.pkg)
		fmt.Fprintf(&driver, "%s %q\n", base, target.pkg)
		source, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", target.pkg, target.file))
		if err != nil {
			t.Fatal(err)
		}
		if strings.Count(string(source), target.original) != 1 {
			t.Fatalf("expected one patch site in %s", target.pkg)
		}
		for _, variant := range []struct{ name, replacement string }{
			{"rewrite", target.rewrite}, {"mutation", target.mutation},
		} {
			pkg := unicodeCopyPackage(target, variant.name)
			fmt.Fprintf(&driver, "%s %q\n", filepath.Base(pkg), pkg)
			write(filepath.Join(filepath.Base(pkg), target.file),
				strings.Replace(string(source), target.original, variant.replacement, 1))
		}
		for _, suffix := range []string{"", "rewrite", "mutation"} {
			fmt.Fprintf(&calls, "for _, r := range inputs { fmt.Println(%s%s.%s(r)) }\n", base, suffix, target.function)
		}
	}
	driver.WriteString(")\nfunc main() {\ninputs := []rune{")
	for _, r := range inputs {
		fmt.Fprintf(&driver, "%d,", r)
	}
	driver.WriteString("}\n")
	driver.WriteString(calls.String())
	driver.WriteString("}\n")
	write("oracle/main.go", driver.String())
}

func unicodeNativeResults(t *testing.T, targets []unicodeTarget, sampleCount int) [][][]bool {
	t.Helper()
	out, err := exec.Command("go", "run", "./oracle").CombinedOutput()
	if err != nil {
		t.Fatalf("native Unicode oracle: %v\n%s", err, out)
	}
	values := strings.Fields(string(out))
	if len(values) != len(targets)*3*sampleCount {
		t.Fatalf("unexpected native output: %s", out)
	}
	result := make([][][]bool, len(targets))
	for i := range result {
		result[i] = make([][]bool, 3)
		for j := range result[i] {
			result[i][j] = make([]bool, sampleCount)
			for k := range result[i][j] {
				if values[0] != "true" && values[0] != "false" {
					t.Fatalf("invalid native result %q", values[0])
				}
				result[i][j][k], values = values[0] == "true", values[1:]
			}
		}
	}
	return result
}

func checkUnicodeProof(t *testing.T, args []string, examples, function string, bits int, mutation bool) {
	t.Helper()
	args = append(append([]string{"check"}, args...), "-contract", filepath.Join(examples, function+".lean"),
		"-proof", filepath.Join(examples, function+"Proof.lean"))
	var out bytes.Buffer
	err := run(args, &out)
	var got struct {
		report
		Bits             int                `json:"int_bits"`
		Interfaces       renderedInterfaces `json:"render_interfaces"`
		InterfacesDigest string             `json:"render_interfaces_sha256"`
	}
	if e := json.Unmarshal(out.Bytes(), &got); e != nil {
		t.Fatalf("decode proof report: %v (check: %v)", e, err)
	}
	if got.Bits != bits || len(got.Certificate) != 64 {
		t.Fatalf("missing width or translation certificate: %v\n%.1000s", err, out.String())
	}
	if len(got.Interfaces.Functions) != 1 || len(got.InterfacesDigest) != 64 {
		t.Fatalf("missing rendering interface evidence: %+v", got.Interfaces)
	}
	iface := got.Interfaces.Functions[0]
	if iface.Adapter != "direct" || iface.LeanResult != "Bool" || iface.MayPanic ||
		iface.MayExhaust || iface.MayReject || iface.Writable || len(iface.Binders) != 1 {
		t.Fatalf("unexpected predicate interface: %+v", iface)
	}
	value := iface.Binders[0].Value
	if value.GoType != "int32" || value.LeanType != "Int" || value.Width != 32 ||
		!value.Signed || value.Min != "-2147483648" || value.Max != "2147483647" {
		t.Fatalf("unexpected rune domain: %+v", value)
	}
	if mutation {
		if err == nil || got.Status != "unknown" || !strings.Contains(got.Diagnostics, "Proof.lean:") {
			t.Fatalf("mutation did not fail at the property proof: %v\n%.1000s", err, got.Diagnostics)
		}
	} else if err != nil || got.Status != "model_proved" || got.Translation != "ir_model_agreement" {
		t.Fatalf("check: %v, status=%q translation=%q\n%.1500s", err, got.Status, got.Translation, got.Diagnostics)
	}
}

func checkUnicodeModels(t *testing.T, args []string, inputs []rune, native []bool) string {
	t.Helper()
	var out bytes.Buffer
	if err := run(append([]string{"extract"}, args...), &out); err != nil {
		t.Fatal(err)
	}
	var program core.Program
	if err := json.Unmarshal(out.Bytes(), &program); err != nil {
		t.Fatal(err)
	}
	if len(program.Inputs) != 1 || program.Inputs[0] != "int32" {
		t.Fatalf("unexpected rune IR domain: %v", program.Inputs)
	}
	out.Reset()
	if err := run(append([]string{"emit"}, args...), &out); err != nil {
		t.Fatal(err)
	}
	var audit strings.Builder
	audit.WriteString("import Model\nexample : Int → Bool := implementation\n")
	for i, r := range inputs {
		got, err := core.Eval(&program, []core.Value{{Word: uint64(int64(r))}})
		want := core.Value{}
		if native[i] {
			want.Word = 1
		}
		if err != nil || len(got) != 1 || got[0].Word != want.Word {
			t.Errorf("IR on rune %d: got %v (%v), native=%t", r, got, err, native[i])
		}
		fmt.Fprintf(&audit, "example : implementation (%d) = %t := by decide\n", r, native[i])
		fmt.Fprintf(&audit, "example : interpreted (%d) = %t := by decide\n", r, native[i])
	}
	audit.WriteString("theorem checked : Agreement := validated\n#print axioms checked\n")
	if _, diagnostics, err := check.RunModules([]check.Module{
		{Name: "Model", Source: out.String()},
		{Name: "Audit", Source: audit.String()},
	}); err != nil {
		t.Fatalf("Lean differential: %v\n%.2000s", err, diagnostics)
	}
	return out.String()
}

// Corrupt the executable comparison while preserving the quoted IR and show
// both outcomes at the native witness before checking certificate rejection.
func checkUnicodeTranslationMutation(t *testing.T, model string, witness rune) {
	t.Helper()
	executable, certificate, ok := strings.Cut(model, "-- Agreement certificate")
	if !ok {
		t.Fatal("missing agreement certificate")
	}
	lowerBound := fmt.Sprintf("(%d : Int) ≤", witness)
	if strings.Count(executable, lowerBound) != 1 {
		t.Fatal("expected one executable lower endpoint comparison")
	}
	mutated := strings.Replace(executable, lowerBound, fmt.Sprintf("(%d : Int) <", witness), 1)
	mutated += "-- Agreement certificate" + certificate
	prefix, _, ok := strings.Cut(mutated, "theorem validated")
	if !ok {
		t.Fatal("missing agreement theorem")
	}
	audit := fmt.Sprintf(`import Model
theorem checked : implementation %d = false ∧ interpreted %d = true := by decide
#print axioms checked
`, witness, witness)
	if _, diagnostics, err := check.RunModules([]check.Module{
		{Name: "Model", Source: prefix},
		{Name: "Audit", Source: audit},
	}); err != nil {
		t.Fatalf("translation mutation witness: %v\n%.1500s", err, diagnostics)
	}
	if _, diagnostics, err := check.RunModules([]check.Module{
		{Name: "Model", Source: mutated},
		auditModule(false, nil),
	}); err == nil || !strings.Contains(diagnostics, "tactic 'rfl' failed") {
		t.Fatalf("expected agreement rejection: %v\n%.1500s", err, diagnostics)
	}
}
