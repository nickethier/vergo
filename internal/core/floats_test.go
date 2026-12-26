package core_test

import (
	"encoding/json"
	"fmt"
	"math"
	"os/exec"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"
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
		"Smaller": "expected integer min/max",
		"Same":    "comparison of values that contain floating-point numbers",
		"Lookup":  "unsupported local map type",
		"Boxed":   "comparison of two interfaces",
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
	op := func(op, typ string, args ...*core.Expr) *core.Expr { return &core.Expr{Op: op, Type: typ, Args: args} }
	x, y := arg(0, "float64"), arg(1, "float64")
	sum := op("float-add", "float64", x, y)
	abs := func(x *core.Expr, mask string) *core.Expr {
		return op("float-bits", "float64", op("&^", "uint64", op("float-bits", "uint64", x), number("uint64", mask)))
	}
	for name, e := range map[string]*core.Expr{"sum": sum, "math.Abs of a sum": abs(sum, "9223372036854775808"), "math.Abs beside a sum": op("float-mul", "float64", sum, abs(x, "9223372036854775808")),
		"conversions": op("convert", "float64", op("convert", "float32", x)), "converted integer": op("convert", "float64", number("int8", "-3"))} {
		if err := core.Validate(program(two, "float64", e)); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	narrow := program([]string{"int64"}, "float32", op("convert", "float32", arg(0, "int64")))
	narrow.Bits = 32
	for name, p := range map[string]*core.Program{
		"sum of mixed widths":  program([]string{"float64", "float32"}, "float64", op("float-add", "float64", x, arg(1, "float32"))),
		"sum of bits":          program([]string{"float64", "uint64"}, "float64", op("float-add", "float64", x, arg(1, "uint64"))),
		"integer sum":          program([]string{"uint64", "uint64"}, "uint64", op("float-add", "uint64", arg(0, "uint64"), arg(1, "uint64"))),
		"conversion operator":  program([]string{"float64"}, "int64", op("convert", "int64", x)),
		"unchecked range":      program(two, "int8", op("truncate", "int8", x)),
		"truncated integer":    program([]string{"int64"}, "int32", op("truncate", "int32", arg(0, "int64"))),
		"truncated to float":   program(two, "float32", op("truncate", "float32", x)),
		"truncated to bool":    program(two, "bool", op("truncate", "bool", x)),
		"sum of one":           program(two, "float64", op("float-add", "float64", x)),
		"bits of a sum":        program(two, "uint64", op("float-bits", "uint64", sum)),
		"other mask":           program(two, "float64", abs(sum, "1")),
		"bits beside a sum":    program(two, "bool", op("==", "bool", op("float-bits", "uint64", x), op("float-bits", "uint64", abs(sum, "9223372036854775808")))),
		"integer operator":     program(two, "float64", &core.Expr{Op: "+", Type: "float64", Args: []*core.Expr{arg(0, "float64"), arg(1, "float64")}}),
		"mixed widths":         program([]string{"float64", "float32"}, "bool", &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{arg(0, "float64"), arg(1, "float32")}}),
		"bits as number":       program([]string{"float64", "uint64"}, "bool", &core.Expr{Op: "<", Type: "bool", Args: []*core.Expr{arg(0, "float64"), arg(1, "uint64")}}),
		"wide constant":        program(nil, "float32", number("float32", "4294967296")),
		"decimal":              program(nil, "float64", number("float64", "1.5")),
		"negative bits":        program(nil, "float64", number("float64", "-1")),
		"narrow cast":          program(two, "uint32", &core.Expr{Op: "float-bits", Type: "uint32", Args: []*core.Expr{arg(0, "float64")}}),
		"signed cast":          program(two, "int64", &core.Expr{Op: "float-bits", Type: "int64", Args: []*core.Expr{arg(0, "float64")}}),
		"negate integer":       program([]string{"uint64"}, "uint64", &core.Expr{Op: "float-negate", Type: "uint64", Args: []*core.Expr{arg(0, "uint64")}}),
		"negate widens":        program([]string{"float32"}, "float64", &core.Expr{Op: "float-negate", Type: "float64", Args: []*core.Expr{arg(0, "float32")}}),
		"converted to itself":  program(two, "float64", op("convert", "float64", x)),
		"converted to integer": program(two, "int64", op("convert", "int64", x)),
		"converted Boolean":    program(two, "float64", op("convert", "float64", number("bool", "true"))),
		"converted string":     program([]string{"string"}, "float64", op("convert", "float64", arg(0, "string"))),
		"two converted":        program(two, "float32", op("convert", "float32", x, y)),
		"bits of a conversion": program(two, "uint32", op("float-bits", "uint32", op("convert", "float32", x))),
		"conversion cuts off":  narrow,
	} {
		if err := core.Validate(p); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
	narrow.Bits = 64
	if err := core.Validate(narrow); err != nil {
		t.Error(err)
	}
}

const arithmeticFixture = "../../testdata/conformance/m72_float_arithmetic"

// oneNaN is the NaN that the model returns for every NaN result.
func oneNaN(bits uint64, width int) uint64 {
	if width == 32 {
		if bits&^(1<<31) > 0x7f800000 {
			return 0x7fc00000
		}
	} else if bits&^(1<<63) > 0x7ff<<52 {
		return 0x7ff8000000000001
	}
	return bits
}

// Compare compiled arithmetic with fresh and restored IR and both Lean
// definitions. The operands are all pairs of 22 special values, and random
// numbers of any size and of about the same size.
func TestFloatArithmeticOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	t.Setenv("GOAMD64", "v1")
	type row struct {
		Name    string
		In, Out []uint64
	}
	counts := map[string]int{
		"Add": 684, "Sub": 684, "Mul": 684, "Div": 684, "Add32": 684, "Sub32": 684, "Mul32": 684, "Div32": 684,
		"Discount": 114, "Gap": 114, "Account.Pay": 114, "Share": 114, "Total": 115, "Tenths": 1,
		"Int": 186, "Int64": 186, "Uint64": 186, "Int64to32": 186, "Uint64to32": 186, "Uint8to32": 93, "Mean": 186, "Narrow": 168, "Widen": 122,
	}
	sources := map[string]string{}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, arithmeticFixture, "TestNativeArithmetic")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("arithmetic/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range counts {
				if bits == 32 && strings.HasSuffix(name, "64to32") {
					// Go cuts this number off instead of rounding it.
					want := row{name, []uint64{129565152895264}, []uint64{1458285945}}
					if !slices.ContainsFunc(rows[name], func(r row) bool { return reflect.DeepEqual(r, want) }) {
						t.Errorf("%s: Go now rounds on 386", name)
					}
					if _, err := core.Load(arithmeticFixture, ".", name); err == nil || !strings.Contains(err.Error(), "unsupported conversion") {
						t.Errorf("%s: %v", name, err)
					}
					continue
				}
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, arithmeticFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					core.Obligations(p) // Describes every operation.
					width := 64
					if len(p.Results) != 0 && p.Results[0] == "float32" {
						width = 32
					}
					var probes strings.Builder
					var table []string
					for _, r := range rows[name] {
						var args, want []core.Value
						var in []string
						for i, n := range r.In {
							text := fmt.Sprint(n)
							if strings.HasPrefix(p.Inputs[min(i, len(p.Inputs)-1)], "int") {
								text = fmt.Sprintf("(%d)", int64(n))
							}
							args, in = append(args, core.Value{Word: n}), append(in, text)
						}
						out := oneNaN(r.Out[0], width)
						want = []core.Value{{Word: out}}
						input, output := strings.Join(in, " "), fmt.Sprint(out)
						fuel := 0
						switch name {
						case "Account.Pay":
							balance := oneNaN(r.Out[1], 64)
							if r.Out[0] == 0 {
								balance = r.In[0] // An unchanged NaN keeps its bits.
							}
							args = []core.Value{{Fields: slices.Clone(args[:2])}, args[2]}
							want = []core.Value{{Word: r.Out[0]}, {Fields: []core.Value{{Word: balance}, {Word: r.Out[2]}}}}
							input = "⟨" + strings.Join(in[:2], ",") + "⟩ " + in[2]
							output = fmt.Sprintf("(%t,⟨%d,%d⟩)", r.Out[0] == 1, balance, r.Out[2])
						case "Total":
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
						if count == 684 { // One check of many pairs is faster than a check for each.
							table = append(table, fmt.Sprintf("(%s, %s)", strings.Join(in, ", "), output))
						}
					}
					// The kernel divides large numbers much faster than the elaborator.
					examples := strings.ReplaceAll(probes.String(), "by decide", "by decide +kernel")
					if len(table) != 0 {
						examples = ""
						for _, fn := range []string{"implementation", "interpreted"} {
							if fn == "interpreted" {
								table = table[:100] // Lean has proved that both forms agree.
							}
							for part := range slices.Chunk(table, 50) {
								examples += fmt.Sprintf("\nexample : ([%s] : List (BitVec %d × BitVec %[2]d × BitVec %[2]d)).all (fun (x, y, r) => %s x y == r) = true := by decide +kernel\n",
									strings.Join(part, ", "), width, fn)
							}
						}
					}
					sources[model+examples] = arch + "/" + name // Most are the same for both processors.
				})
			}
		})
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return
	}
	var group sync.WaitGroup
	slots := make(chan struct{}, runtime.GOMAXPROCS(0))
	for source, name := range sources {
		group.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			if _, out, err := check.Run(source + pageOracleAudit); err != nil {
				t.Errorf("%s: %v %.1600s", name, err, out)
			}
		})
	}
	group.Wait()
}

// A different definition of an operation breaks the comparison with compiled
// Go. A different operation in one of the two forms breaks their agreement.
func TestFloatArithmeticMutations(t *testing.T) {
	t.Setenv("GOWORK", "off")
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("needs Lean")
	}
	_, model := replayModel(t, evalLoad(t, arithmeticFixture, ".", "Discount"))
	add, mul := "Vergo.Float64.add", "Vergo.Float64.mul"
	var probes strings.Builder
	for _, r := range []struct {
		fn   string
		x, y float64
	}{
		{add, 1, 0x1p-53}, {add, 1 + 0x1p-52, 0x1p-53}, {add, math.MaxFloat64, math.MaxFloat64}, {add, math.Copysign(0, -1), math.Copysign(0, -1)},
		{add, 1, -1}, {add, math.Inf(1), 1}, {add, 5e-324, 5e-324}, {add, -3, 1}, {add, math.Inf(1), math.Inf(-1)},
		{mul, 0.1, 0.1}, {mul, -0.1, 0.1}, {mul, 5e-324, 0.5}, {mul, math.Inf(1), 0}, {mul, 0x1p-1022, 0.75}, {mul, 0, -1},
	} {
		z := r.x + r.y
		if r.fn == mul {
			z = r.x * r.y
		}
		fmt.Fprintf(&probes, "\nexample : %s %d %d = %d := by decide +kernel\n", r.fn,
			math.Float64bits(r.x), math.Float64bits(r.y), oneNaN(math.Float64bits(z), 64))
	}
	audit := probes.String() + pageOracleAudit
	if _, out, err := check.Run(model + audit); err != nil {
		t.Fatalf("%v %.1600s", err, out)
	}
	at := strings.Index(model, "-- Agreement certificate")
	for name, edit := range map[string][2]string{
		"ties round up":       {"∧ a / d % 2 = 1", "∧ a / d % 2 ≤ 1"},
		"rounds down":         {"then a / d + 1 else a / d", "then a / d else a / d"},
		"no infinity":         {"  min f.inf (f.hidden", "  max 0 (f.hidden"},
		"subnormal precision": {"let k := log2 12 (a / b) - f.digits", "let k := log2 12 (a / b) + 1 - f.digits"},
		"logarithm":           {"then 2 ^ i + log2 i", "then i + log2 i"},
		"infinity times 0":    {"(if m % f.sign = 0 ∨ n % f.sign = 0 then f.nan", "(if m % f.sign = 0 ∧ n % f.sign = 0 then f.nan"},
		"sign of a product":   {"if m < f.sign ↔ n < f.sign then 0", "if m < f.sign ∨ n < f.sign then 0"},
		"sign of zero":        {"m = f.sign ∧ n = f.sign then f.sign", "m = f.sign ∧ n = f.sign then 0"},
		"opposite infinities": {"∧ m ≠ n then f.nan", "∧ m = n then f.nan"},
		"sign of a sum":       {"else f.sign + round f (-v)", "else round f (-v)"},
	} {
		t.Run(name, func(t *testing.T) {
			if strings.Count(model, edit[0]) != 1 {
				t.Fatalf("%d places to change", strings.Count(model, edit[0]))
			}
			if _, _, err := check.Run(strings.Replace(model, edit[0], edit[1], 1) + audit); err == nil {
				t.Fatal("Lean accepted the change")
			}
		})
	}
	for name, changed := range map[string]string{
		"executable form": strings.Replace(model[:at], "Vergo.Float64.sub price", "Vergo.Float64.add price", 1) + model[at:],
		"quoted form":     model[:at] + strings.Replace(model[at:], "Vergo.Float64.mul", "Vergo.Float64.div", 1),
	} {
		t.Run(name, func(t *testing.T) {
			if changed == model {
				t.Fatal("no change")
			}
			if _, _, err := check.Run(changed + audit); err == nil {
				t.Fatal("Lean accepted the change")
			}
		})
	}
}

func TestFloatArithmeticRejections(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for name, want := range map[string]string{
		"SumBits":  "bits of a floating-point number beside arithmetic",
		"Negative": "bits of a floating-point number beside arithmetic",
		"Shared":   "bits of a floating-point number beside arithmetic",
	} {
		if _, err := core.Load(arithmeticFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// Some processors round x*y + z once, so only separate operations are left.
	for _, tc := range []struct {
		arch, level string
		joins       bool
	}{{"386", "", false}, {"amd64", "v1", false}, {"amd64", "v2", false}, {"amd64", "v3", true}, {"arm64", "", true}, {"riscv64", "", true}} {
		t.Setenv("GOARCH", tc.arch)
		t.Setenv("GOAMD64", tc.level)
		for name, both := range map[string]bool{"Discount": true, "Mul": false, "Total": false, "Share": false} {
			_, err := core.Load(arithmeticFixture, ".", name)
			if rejected := err != nil && strings.Contains(err.Error(), "may join"); rejected != (both && tc.joins) || err != nil && !rejected {
				t.Errorf("%s on %s %s: %v", name, tc.arch, tc.level, err)
			}
		}
	}
}

// Compare conversions to integers with compiled Go. Where the type cannot hold
// the number, Go returns a number that depends on the processor and the model
// panics.
func TestFloatToIntegerOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	t.Setenv("GOAMD64", "v1")
	names := []string{"ToInt", "ToInt8", "ToInt32", "ToInt64", "ToUint8", "ToUint32", "ToUint64", "FromFloat32", "Whole"}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			type row struct {
				Name    string
				In, Out []uint64
			}
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, arithmeticFixture, "TestNativeTruncation")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("arithmetic/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for _, name := range names {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, arithmeticFixture, ".", name)
					q, model := replayModel(t, p)
					core.Obligations(p) // Describes every operation.
					var probes strings.Builder
					inside := 0
					for _, r := range rows[name] {
						var args []core.Value
						for _, n := range r.In {
							args = append(args, core.Value{Word: n})
						}
						input, output := strings.Join(strings.Fields(strings.Trim(fmt.Sprint(r.In), "[]")), ","), ".panic"
						status, want := core.Panicked, []core.Value(nil)
						if len(r.Out) != 0 {
							inside++
							status, want = core.Returned, []core.Value{{Word: r.Out[0]}}
							output = fmt.Sprintf("(.done %d)", r.Out[0])
							if strings.HasPrefix(p.Results[0], "int") {
								output = fmt.Sprintf("(.done (%d))", int64(r.Out[0]))
							}
						}
						if name == "Whole" {
							args = []core.Value{{Fields: args}}
							input = "[" + input + "] 5"
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.ExecuteFuel(p, args, 5)
							if err != nil || got.Status != status || !reflect.DeepEqual(got.Results, want) {
								t.Fatalf("%s %s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						oracleExample(&probes, input, output)
					}
					if inside < 20 || inside > len(rows[name])-10 {
						t.Fatalf("%d of %d observations are in range", inside, len(rows[name]))
					}
					checkOracleLean(t, model, strings.ReplaceAll(probes.String(), "by decide", "by decide +kernel"))
				})
			}
		})
	}
}

// A conversion that panics leaves no new state behind.
func TestFloatToIntegerInReceiver(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	t.Setenv("GOAMD64", "v1")
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		p := evalLoad(t, arithmeticFixture, ".", "Account.Convert")
		q, model := replayModel(t, p)
		core.Obligations(p)
		var probes strings.Builder
		for _, balance := range []float64{7.5, -7.5, 1e30, math.NaN()} {
			state := []core.Value{{Word: math.Float64bits(balance)}, {Word: 3}}
			args := []core.Value{{Fields: state}, {Word: math.Float64bits(0.5)}}
			status, want, output := core.Panicked, []core.Value(nil), ".panic"
			if math.Abs(balance) < 1e18 {
				bits := math.Float64bits(float64(int64(balance * 0.5)))
				status, want = core.Returned, []core.Value{{Fields: []core.Value{{Word: bits}, {Word: 3}}}}
				output = fmt.Sprintf("(.done ⟨%d,3⟩)", bits)
			}
			for _, p := range []*core.Program{p, q} {
				got, err := core.Execute(p, args)
				if err != nil || got.Status != status || !reflect.DeepEqual(got.PostState, want) {
					t.Fatalf("%s %v: got %+v %v, want %v", arch, balance, got, err, want)
				}
			}
			oracleExample(&probes, fmt.Sprintf("⟨%d,3⟩ %d", state[0].Word, args[1].Word), output)
		}
		checkOracleLean(t, model, strings.ReplaceAll(probes.String(), "by decide", "by decide +kernel"))
	}
}
