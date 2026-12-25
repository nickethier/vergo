package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const scalarFixture = "../../testdata/conformance/m50_scalars"

// Compare compiled methods on named numbers and Booleans, and their callers,
// with fresh and restored IR and both Lean definitions.
func TestScalarMethods(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []int64
		Panic   bool
	}
	type shape struct {
		in, out string // One letter for each value: int, word or bool.
		outcome bool   // The result is a Vergo.Outcome.
		count   int
	}
	shapes := map[string]shape{
		"State.CanEdit": {"i", "b", false, 7},
		"State.Next":    {"i", "i", false, 7},
		"Level.Raise":   {"ww", "w", false, 36},
		"Climb":         {"ww", "w", false, 24},
		"Cents.Share":   {"ii", "ib", true, 30},
		"Cents.Per":     {"ii", "i", true, 30},
		"Access.Or":     {"bb", "b", false, 4},
		"Job.Retry":     {"iw", "b", false, 28},
		"Job.Advance":   {"iw", "biw", false, 28},
	}
	lean := func(kinds string, words []int64) []string {
		var out []string
		for i, w := range words {
			switch kinds[i] {
			case 'b':
				out = append(out, fmt.Sprint(w == 1))
			case 'i':
				out = append(out, fmt.Sprintf("(%d)", w))
			default:
				out = append(out, fmt.Sprint(w))
			}
		}
		return out
	}
	values := func(words []int64) []core.Value {
		var out []core.Value
		for _, w := range words {
			out = append(out, core.Value{Word: uint64(w)})
		}
		return out
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, scalarFixture, "TestNativeScalars")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("scalars/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, scalarFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						args, want := values(r.In), values(r.Out)
						input, output := " "+strings.Join(lean(shape.in, r.In), " "), "("+strings.Join(lean(shape.out, r.Out), ",")+")"
						if strings.HasPrefix(name, "Job.") {
							args = []core.Value{{Fields: args}}
							input = " ⟨" + strings.Join(lean(shape.in, r.In), ",") + "⟩"
						}
						if name == "Job.Advance" {
							want = []core.Value{want[0], {Fields: want[1:]}}
							cells := lean(shape.out, r.Out)
							output = "(" + cells[0] + ",⟨" + strings.Join(cells[1:], ",") + "⟩)"
						}
						if shape.outcome {
							output = "(.done " + output + ")"
						}
						if r.Panic {
							output = ".panic"
						}
						fuel := 0
						if name == "Climb" {
							fuel = int(r.In[1]) + 1
							output = "(.done " + output + ")"
							oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
							input = fmt.Sprintf("%s %d", input, fuel)
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if fuel != 0 {
								if short, err := core.ExecuteFuel(p, args, fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s%s: got %+v %v with too little fuel", name, input, short, err)
								}
								got, err = core.ExecuteFuel(p, args, fuel)
							}
							status := core.Returned
							if r.Panic {
								status, want = core.Panicked, nil
							}
							if err != nil || got.Status != status || !r.Panic && !reflect.DeepEqual(slices.Concat(got.Results, got.PostState), want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, r)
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

func TestScalarMethodUses(t *testing.T) {
	for name, want := range map[string]string{
		"State.Close": "expected a struct receiver",
		"Level.Down":  "recursive call",
		"Expression":  "unsupported callee",
		"Shown":       "unsupported local storage",
		"Phase.Half":  "expected struct, number, bool, string, slice, array or map receiver",
		"ID.Valid":    "expected a declared value receiver",
	} {
		if _, err := core.Load(scalarFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}
