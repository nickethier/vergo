//go:build stdlib

package main

import (
	"bytes"
	"cmp"
	"encoding/json"
	"fmt"
	"math/bits"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

type target struct{ pkg, fn, kind, proof, helper string }

var orderedTargets = []target{
	{"cmp", "Less", "less", "Less", ""},
	{"cmp", "Compare", "compare", "Compare", ""},
	{"slices", "IsSorted", "sorted", "IsSorted", "Less"},
	{"slices", "Compare", "lex", "SliceCompare", "Compare"},
	{"math/bits", "Add64", "add64", "Add64", ""},
	{"slices", "BinarySearch", "binary", "BinarySearch", "Less"},
}

func (c target) args(action string) []string {
	a := []string{action, "-profile", "ordered", "-spec", c.kind, "-pkg", c.pkg, "-func", c.fn}
	if action == "check" {
		a = append(a, "-proof", "../../examples/ordered/"+c.proof+".proof")
		if c.helper != "" {
			a = append(a, "-helper-proof", "../../examples/ordered/"+c.helper+".proof")
		}
	}
	return a
}
func TestOrderedChecks(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Setenv("GOARCH", arch)
		for _, c := range orderedTargets {
			t.Run(c.kind+arch, func(t *testing.T) {
				var b bytes.Buffer
				err := run(c.args("check"), &b)
				var r struct {
					Status, Diagnostics, Translation, Helper string
					Bits                                     int    `json:"int_bits"`
					Cert                                     string `json:"certificate_sha256"`
					Callee                                   string `json:"helper_ir_sha256"`
					HelperProof                              string `json:"helper_proof_sha256"`
				}
				if e := json.Unmarshal(b.Bytes(), &r); e != nil || err != nil || r.Bits != bits || r.Status != "model_proved" || r.Translation != "ordered_ir_model_agreement" || len(r.Cert) != 64 {
					t.Fatalf("%v %v %+v", err, e, r)
				}
				if c.helper != "" && (r.Helper != "cmp."+c.helper || len(r.Callee) != 64 || len(r.HelperProof) != 64) {
					t.Fatalf("missing dependency: %+v", r)
				}
			})
		}
	}
}

func TestOrderedBindings(t *testing.T) {
	for _, c := range orderedTargets {
		var b bytes.Buffer
		if err := run(c.args("extract"), &b); err != nil {
			t.Fatal(err)
		}
		var bundle struct{ Program, Callee json.RawMessage }
		if err := json.Unmarshal(b.Bytes(), &bundle); err != nil || bundle.Program == nil || (bundle.Callee != nil) != (c.helper != "") {
			t.Fatal(c.kind, err)
		}
	}
	for _, args := range [][]string{
		{"check", "-profile", "ordered", "-pkg", "slices", "-func", "IsSorted", "-spec", "sorted", "-proof", "../../examples/ordered/IsSorted.proof"},
		{"extract", "-profile", "ordered", "-pkg", "slices", "-func", "Compare", "-spec", "sorted"},
		{"extract", "-profile", "ordered", "-pkg", "cmp", "-func", "Less", "-spec", "compare"},
		{"emit", "-profile", "ordered", "-pkg", "cmp", "-func", "Less", "-spec", "less", "-helper-proof", "unused"},
	} {
		if run(args, &bytes.Buffer{}) == nil {
			t.Fatal("accepted incompatible arguments", args)
		}
	}
}

func leanSlice(xs []uint64) string { return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ") }
func TestOrderedNative(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	max := ^uint64(0)
	values := []uint64{0, 1, 2, 1 << 63, max}
	inputs := [][]uint64{nil, {}, {0}, {max}, {1, 1}, {0, 1, 1, 2}, {0, 1 << 63, max}, {1, 0}, {0, 2, 1}}
	for _, c := range orderedTargets {
		t.Run(c.kind, func(t *testing.T) {
			var b bytes.Buffer
			if err := run(c.args("emit"), &b); err != nil {
				t.Fatal(err)
			}
			model := b.String()
			b.Reset()
			b.WriteString("import Model\n")
			n := 0
			example := func(args, result string) {
				fmt.Fprintf(&b, "\nexample : implementation %s = %s := by decide\n", args, result)
				fmt.Fprintf(&b, "example : interpreted %s = %s := by decide\n", args, result)
				n++
			}
			switch c.kind {
			case "less", "compare":
				for _, x := range values {
					for _, y := range values {
						result := fmt.Sprintf("(%d)", cmp.Compare(x, y))
						if c.kind == "less" {
							result = fmt.Sprint(cmp.Less(x, y))
						}
						example(fmt.Sprintf("%d %d", x, y), result)
					}
				}
			case "add64":
				for _, x := range values {
					for _, y := range values {
						for carry := range uint64(2) {
							sum, out := bits.Add64(x, y, carry)
							example(fmt.Sprintf("%d %d %d", x, y, carry), fmt.Sprintf("(%d, %d)", sum, out))
						}
					}
				}
			case "sorted":
				for _, xs := range inputs {
					v := 0
					if slices.IsSorted(xs) {
						v = 1
					}
					example(leanSlice(xs)+" []", fmt.Sprintf(".done %d", v))
				}
			case "lex":
				for _, xs := range inputs {
					for _, ys := range inputs {
						example(leanSlice(xs)+" "+leanSlice(ys), fmt.Sprintf(".done (%d)", slices.Compare(xs, ys)))
					}
				}
			case "binary":
				for _, xs := range inputs {
					if !slices.IsSorted(xs) {
						continue
					}
					for _, x := range values {
						i, found := slices.BinarySearch(xs, x)
						example(fmt.Sprintf("%s %d", leanSlice(xs), x), fmt.Sprintf("some (%d, %t)", i, found))
					}
				}
			}
			b.WriteString("\ntheorem checked : Agreement := validated\n#print axioms checked\n")
			if _, out, err := check.RunModules([]check.Module{
				{Name: "Model", Source: model},
				{Name: "Audit", Source: b.String()},
			}); err != nil {
				t.Fatalf("%v %.600s", err, out)
			}
			t.Logf("%d observations", n)
		})
	}
}

// Keep the quotation fixed and require that each mutant still elaborates by
// itself. Only the agreement proof should prevent it from validating.
func TestOrderedCertificateMutations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	for _, tc := range []struct{ kind, from, to string }{
		{"less", "(Callee0.implementation x)", "(!(Callee0.implementation x))"},
		{"compare", "x < y", "x ≤ y"},
		{"sorted", "(xs.length : Int) - 1", "(xs.length : Int) - 2"},
		{"lex", "i ≥ (ys.length : Int)", "i > (ys.length : Int)"},
		{"add64", "(63 : Nat)", "(62 : Nat)"},
		{"binary", "lo < hi", "lo ≤ hi"},
	} {
		t.Run(tc.kind, func(t *testing.T) {
			var c target
			for _, v := range orderedTargets {
				if v.kind == tc.kind {
					c = v
				}
			}
			var b bytes.Buffer
			if err := run(c.args("emit"), &b); err != nil {
				t.Fatal(err)
			}
			model := b.String()
			mutant := strings.Replace(model, tc.from, tc.to, 1)
			if mutant == model {
				t.Fatal("no mutation")
			}
			cut := strings.LastIndex(mutant, "-- Agreement certificate")
			if cut < 0 {
				t.Fatal("missing agreement proof")
			}
			if _, out, err := check.RunModules([]check.Module{
				{Name: "Model", Source: mutant[:cut]},
				{Name: "Audit", Source: "import Model\ntheorem checked : True := by trivial\n#print axioms checked\n"},
			}); err != nil {
				t.Fatal(err, out)
			}
			if _, out, err := check.RunModules([]check.Module{
				{Name: "Model", Source: mutant},
				auditModule(false, nil),
			}); err == nil || !strings.Contains(out, "error: tactic 'rfl' failed") {
				t.Fatalf("expected agreement rejection: %v %.500s", err, out)
			}
		})
	}
}
