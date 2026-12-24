package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const (
	partialFixture = "../../testdata/conformance/m51_partial"
	limiterRule    = "skipped_fields.example.org/vergo/conformance/m51.Limiter"
	poolRule       = "skipped_fields.example.org/vergo/conformance/m51.Pool"
)

// Compare compiled functions, which run with empty and filled fields that have
// no model, with fresh and restored IR and both Lean definitions.
func TestPartialStructs(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []uint64
	}
	shapes := map[string]struct {
		structs int // pairs of words at the start of the input
		flags   []bool
		rules   []string
		count   int
	}{
		// The method that Keeps calls gets the struct.
		"Keeps": {flags: []bool{true}, rules: []string{limiterRule}, count: 20},
		"Share": {structs: 2, flags: []bool{false}, rules: []string{limiterRule, poolRule}, count: 80},
		"Spare": {structs: 1, flags: []bool{false}, rules: []string{limiterRule}, count: 4},
		"Twice": {structs: 1, flags: []bool{false, true}, rules: []string{limiterRule}, count: 20},
		"Zero":  {structs: 1, flags: []bool{true}, rules: []string{limiterRule}, count: 20},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, partialFixture, "TestNativePartial")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("partial/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, partialFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					rules := core.ModelAssumptions([]*core.Program{q})
					if len(rules) != len(shape.rules) {
						t.Fatalf("assumptions %v", rules)
					}
					for _, key := range shape.rules {
						if rules[key] == "" {
							t.Fatalf("no assumption %s in %v", key, rules)
						}
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var lean, results []string
						for i := range shape.structs {
							args = append(args, fields(r.In[2*i:2*i+2]...))
							lean = append(lean, fmt.Sprintf("⟨%d,%d⟩", r.In[2*i], r.In[2*i+1]))
						}
						if name == "Share" {
							args = []core.Value{{Fields: args}}
							lean = []string{"⟨" + strings.Join(lean, ",") + "⟩"}
						}
						for _, x := range r.In[2*shape.structs:] {
							args = append(args, core.Value{Word: x})
							lean = append(lean, fmt.Sprint(x))
						}
						for i, x := range r.Out {
							want = append(want, core.Value{Word: x})
							if shape.flags[i] {
								results = append(results, fmt.Sprint(x != 0))
							} else {
								results = append(results, fmt.Sprint(x))
							}
						}
						for _, p := range []*core.Program{p, q} {
							if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
								t.Fatalf("%s %v: got %+v %v, want %+v", name, r.In, got, err, want)
							}
						}
						oracleExample(&probes, " "+strings.Join(lean, " "), "("+strings.Join(results, ",")+")")
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// Each message names the field, or the struct that would carry it out.
func TestPartialStructUses(t *testing.T) {
	for name, want := range map[string]string{
		"Boxed":        "conversion to an interface of",
		"Converted":    "conversion of",
		"Full":         "field onFull of type func()",
		"Give":         "result of type",
		"Indirect":     "Names(t2): probes.go",
		"Last":         "field last of type *uint64",
		"Made":         "result of type",
		"Named":        "field names of type map[string]uint64",
		"Names":        "field names of type map[string]uint64",
		"Notes":        "field names of type map[string]uint64",
		"Saved":        "assignment of",
		"Waits":        "field wake of type chan struct{}",
		"Limiter.Room": "unsupported argument",
	} {
		if _, err := core.Load(partialFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that returns, compares or forgets fields
// that have no model.
func TestPartialStructBoundary(t *testing.T) {
	const limiter = "record:example.org/vergo/conformance/m51.Limiter"
	arg := &core.Expr{Op: "arg", Type: limiter}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"result": {"Spare", "result has fields", func(p *core.Program) {
			p.Results = []string{limiter}
			p.Entry = &core.Node{Kind: "return", Values: []*core.Expr{arg}}
		}},
		"comparison": {"Spare", "invalid comparison type", func(p *core.Program) {
			p.Results = []string{"bool"}
			p.Entry = &core.Node{Kind: "return", Values: []*core.Expr{{Op: "==", Type: "bool", Args: []*core.Expr{arg, arg}}}}
		}},
		"callee forgets": {"Twice", "inconsistent record schema", func(p *core.Program) {
			r := p.Callees[0].Records[limiter]
			r.Skipped = nil
			p.Callees[0].Records = map[string]core.Record{limiter: r}
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, partialFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}
