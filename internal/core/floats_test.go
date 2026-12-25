package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const floatFixture = "../../testdata/conformance/m71_floats"

// Compare compiled comparisons, constants, sign changes and bit casts with
// fresh and restored IR and both Lean definitions, on zeros, subnormal numbers,
// infinities and NaNs.
func TestFloatOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []uint64
	}
	counts := map[string]int{
		"Clamp": 58, "Order": 289, "Order32": 133, "Range.Raise": 58, "Largest": 59, "Above": 58, "Rate": 6, "Step": 8,
		"Finite": 17, "Magnitude": 17, "Opposite": 17,
		"Ratio.Valid": 20, "Grade": 20, "Opposite32": 20, "Next": 20,
	}
	words := func(ns []uint64) (values []core.Value, texts []string) {
		for _, n := range ns {
			values = append(values, core.Value{Word: n})
			texts = append(texts, fmt.Sprint(n))
		}
		return
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, floatFixture, "TestNativeFloats")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("floats/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range counts {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, floatFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					core.Obligations(p) // Describes every operation that leads to a panic site.
					var probes strings.Builder
					for _, r := range rows[name] {
						args, in := words(r.In)
						want, out := words(r.Out)
						input, output := strings.Join(in, " "), strings.Join(out, ",")
						fuel := 0
						switch name {
						case "Finite", "Ratio.Valid":
							output = fmt.Sprint(r.Out[0] == 1)
						case "Range.Raise":
							args = []core.Value{{Fields: args[:3]}, args[3]}
							want = []core.Value{want[0], {Fields: want[1:]}}
							input = "⟨" + strings.Join(in[:3], ",") + "⟩ " + in[3]
							output = fmt.Sprintf("(%t,⟨%s⟩)", r.Out[0] == 1, strings.Join(out[1:], ","))
						case "Rate":
							args = []core.Value{{Slice: r.In}}
							input = "[" + strings.Join(in, ",") + "]"
						case "Above":
							fuel = 3
							args = []core.Value{{Fields: args[:2]}, args[2]}
							want = []core.Value{{Fields: want}}
							input = fmt.Sprintf("[%s] %s %d", strings.Join(in[:2], ","), in[2], fuel)
							output = "(.done [" + output + "])"
						case "Largest":
							fuel = len(args) + 1
							args = []core.Value{{Fields: slices.Clone(args)}}
							input = fmt.Sprintf("[%s] %d", strings.Join(in, ","), fuel)
							output = "(.done " + output + ")"
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if fuel != 0 {
								got, err = core.ExecuteFuel(p, args, fuel)
							}
							if err != nil || got.Status != core.Returned || !reflect.DeepEqual(slices.Concat(got.Results, got.PostState), want) {
								t.Fatalf("%s %s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						oracleExample(&probes, input, output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// A wrong comparison in one of the two forms breaks their agreement. A wrong
// definition that both use breaks the comparison with compiled Go.
func TestFloatMutations(t *testing.T) {
	t.Setenv("GOWORK", "off")
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("needs Lean")
	}
	const nan, inf = "9221120237041090560", "9218868437227405312"
	const minus0, below0 = "9223372036854775808", "9223372036854775809"
	one := func(fn, in, out string) string {
		return fmt.Sprintf("\nexample : %s %s = %s := by decide\n", fn, in, out)
	}
	probes := one("implementation", "0 "+minus0, "26") + one("implementation", inf+" "+inf, "26") +
		one("implementation", below0+" 0", "35") + one("implementation", "1 "+nan, "32") + one("implementation", nan+" "+nan, "32")
	_, model := replayModel(t, evalLoad(t, floatFixture, ".", "Order"))
	if _, out, err := check.Run(model + probes + pageOracleAudit); err != nil {
		t.Fatalf("%v %.1600s", err, out)
	}
	at := strings.Index(model, "-- Agreement certificate")
	for name, edit := range map[string]func() string{
		"executable form": func() string {
			return strings.Replace(model[:at], "Vergo.Float64.lt a b", "Vergo.Float64.le a b", 1) + model[at:]
		},
		"quoted form": func() string {
			return model[:at] + strings.Replace(model[at:], "Vergo.Float64.lt a b", "Vergo.Float64.lt b a", 1)
		},
		"NaN bound": func() string { return strings.Replace(model, "Prop := inf < n % sign", "Prop := inf ≤ n % sign", 1) },
		"NaN is ordered": func() string {
			return strings.Replace(model, "def eq (sign inf m n : Nat) : Prop := ¬ isNaN sign inf m ∧ ¬ isNaN sign inf n ∧", "def eq (sign inf m n : Nat) : Prop := True ∧ True ∧", 1)
		},
		"negative order": func() string {
			return strings.Replace(model, "else (sign : Int) - (n : Int)", "else (n : Int) - (sign : Int)", 1)
		},
		"zeros differ": func() string {
			return strings.Replace(model, "else (sign : Int) - (n : Int)", "else (sign : Int) - (n : Int) - 1", 1)
		},
	} {
		t.Run(name, func(t *testing.T) {
			changed := edit()
			if changed == model {
				t.Fatal("no change")
			}
			if _, _, err := check.Run(changed + probes + pageOracleAudit); err == nil {
				t.Fatal("Lean accepted the change")
			}
		})
	}
}

func TestFloatRejections(t *testing.T) {
	for name, want := range map[string]string{
		"Fused":   "floating-point arithmetic",
		"Widen":   "unsupported conversion",
		"Count":   "unsupported conversion",
		"Smaller": "expected integer min/max",
		"Same":    "comparison of values that contain floating-point numbers",
		"Lookup":  "unsupported local map type",
		"Boxed":   "unsupported dynamic type",
	} {
		if _, err := core.Load(floatFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validation repeats the checks for IR that did not come from lowering.
func TestFloatForgedIR(t *testing.T) {
	arg := func(i int, typ string) *core.Expr { return &core.Expr{Op: "arg", Type: typ, ID: i} }
	number := func(typ, value string) *core.Expr { return &core.Expr{Op: "const", Type: typ, Value: value} }
	program := func(in []string, result string, e *core.Expr) *core.Program {
		return &core.Program{Version: 1, Package: "p", Function: "F", Bits: 64, Inputs: in, Results: []string{result},
			Entry: &core.Node{Kind: "return", Values: []*core.Expr{e}}}
	}
	two := []string{"float64", "float64"}
	good := program(two, "bool", &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{arg(0, "float64"), arg(1, "float64")}})
	if err := core.Validate(good); err != nil {
		t.Fatal(err)
	}
	for name, p := range map[string]*core.Program{
		"sum":            program(two, "float64", &core.Expr{Op: "+", Type: "float64", Args: []*core.Expr{arg(0, "float64"), arg(1, "float64")}}),
		"mixed widths":   program([]string{"float64", "float32"}, "bool", &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{arg(0, "float64"), arg(1, "float32")}}),
		"bits as number": program([]string{"float64", "uint64"}, "bool", &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{arg(0, "float64"), arg(1, "uint64")}}),
		"wide constant":  program(nil, "float32", number("float32", "4294967296")),
		"decimal":        program(nil, "float64", number("float64", "1.5")),
		"negative bits":  program(nil, "float64", number("float64", "-1")),
		"narrow cast":    program(two, "uint32", &core.Expr{Op: "float-bits", Type: "uint32", Args: []*core.Expr{arg(0, "float64")}}),
		"signed cast":    program(two, "int64", &core.Expr{Op: "float-bits", Type: "int64", Args: []*core.Expr{arg(0, "float64")}}),
		"negate integer": program([]string{"uint64"}, "uint64", &core.Expr{Op: "float-negate", Type: "uint64", Args: []*core.Expr{arg(0, "uint64")}}),
		"negate widens":  program([]string{"float32"}, "float64", &core.Expr{Op: "float-negate", Type: "float64", Args: []*core.Expr{arg(0, "float32")}}),
	} {
		if err := core.Validate(p); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}
