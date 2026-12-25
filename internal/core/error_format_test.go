package core_test

import (
	"encoding/json"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const wrappingFixture = "../../testdata/conformance/m52_wrapping"

// Compare compiled functions that build errors with fmt.Errorf and package
// variables with fresh and restored IR and both Lean definitions.
func TestErrorFormat(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []int64
		Panic   bool
	}
	shapes := map[string]struct {
		out   string // One letter for each result: int or bool.
		count int
	}{
		"Account.Audit":    {"b", 15},
		"Account.Withdraw": {"bii", 90},
		"ParsePort":        {"ib", 8},
		"Wrap":             {"b", 8},
		"Eof":              {"b", 8},
		"Share":            {"b", 12},
		"Drain":            {"ib", 6},
	}
	cells := func(kinds string, words []int64) []string {
		var out []string
		for i, w := range words {
			if kinds != "" && kinds[i] == 'b' {
				out = append(out, fmt.Sprint(w == 1))
			} else {
				out = append(out, fmt.Sprintf("(%d)", w))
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
			for line := range strings.SplitSeq(string(runNativeFixture(t, wrappingFixture, "TestNativeWrapping")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("wrapping/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, wrappingFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					seen := map[int64]bool{}
					var probes strings.Builder
					for _, r := range rows[name] {
						args, want := values(r.In), values(r.Out)
						input, status := " "+strings.Join(cells("", r.In), " "), core.Returned
						var output string
						if r.Panic {
							status, want, output = core.Panicked, nil, ".panic"
						} else {
							seen[r.Out[strings.IndexByte(shape.out, 'b')]] = true
							output = "(" + strings.Join(cells(shape.out, r.Out), ",") + ")"
						}
						if strings.HasPrefix(name, "Account.") {
							args = append([]core.Value{{Fields: args[:2]}}, args[2:]...)
							input = " ⟨" + strings.Join(cells("", r.In[:2]), ",") + "⟩ " + strings.Join(cells("", r.In[2:]), " ")
						}
						if name == "Account.Withdraw" {
							want = []core.Value{want[0], {Fields: want[1:]}}
							c := cells(shape.out, r.Out)
							output = "(" + c[0] + ",⟨" + strings.Join(c[1:], ",") + "⟩)"
						}
						if name == "Share" && !r.Panic {
							output = "(.done " + output + ")"
						}
						run := func(p *core.Program) (core.Outcome, error) { return core.Execute(p, args) }
						if name == "Drain" {
							// Each visit of the loop counts n down by one.
							fuel := int(r.In[0]-r.Out[0]) + 1
							output = "(.done " + strings.Join(cells(shape.out, r.Out), " ") + ")"
							run = func(p *core.Program) (core.Outcome, error) {
								if short, err := core.ExecuteFuel(p, args, fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s%s: got %+v %v with too little fuel", name, input, short, err)
								}
								return core.ExecuteFuel(p, args, fuel)
							}
							oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
							input = fmt.Sprintf("%s %d", input, fuel)
						}
						for _, p := range []*core.Program{p, q} {
							got, err := run(p)
							if err != nil || got.Status != status || !r.Panic && !reflect.DeepEqual(slices.Concat(got.Results, got.PostState), want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						oracleExample(&probes, input, output)
					}
					if name != "Wrap" && len(seen) != 2 {
						t.Fatalf("observed only the outcomes %v", seen)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// Formatting can run code of the program, and a variable can lose its error.
func TestErrorFormatRejections(t *testing.T) {
	for name, want := range map[string]string{
		"Counts":        "may call the Error method of bank.Counted",
		"Hangs":         "may call the String method of bank.Endless",
		"Nested":        "may call the String method of bank.Endless",
		"Recurses":      "may call the String method of bank.Itself",
		"Formats":       "may call the Format method of bank.custom",
		"Waits":         "may call the String method of time.Duration",
		"Other":         "",
		"Passed":        "",
		"Counter.Order": "",
		"ReadCleared":   "",
		"ReadGeneric":   "",
		"ReadAddress":   "",
		"ReadLiteral":   "",
		"ReadInit":      "",
		"ReadNever":     "",
		"ReadAlias":     "",
		"ReadOwn":       "",
		"Is":            "",
	} {
		if _, err := core.Load(wrappingFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		} else if want == "" {
			t.Logf("%s: %v", name, err)
		}
	}
}

// Reports must name both assumptions, also for a helper and after a replay.
func TestErrorFormatAssumptions(t *testing.T) {
	for name, want := range map[string][]string{
		"Account.Withdraw": {"Account.Withdraw.fmt.Errorf", "Account.Withdraw.variable"},
		"Account.Audit":    {"Account.Audit.fmt.Errorf"},
		"Eof":              {"Eof.variable"},
		"Wrap":             {"Wrap.fmt.Errorf", "validPort.fmt.Errorf"},
	} {
		p := evalLoad(t, wrappingFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			keys := slices.Collect(maps.Keys(core.ModelAssumptions([]*core.Program{p})))
			for _, suffix := range want {
				if !slices.ContainsFunc(keys, func(key string) bool {
					return strings.HasPrefix(key, "erased.") && strings.HasSuffix(key, "."+suffix)
				}) {
					t.Errorf("%s: no assumption %s in %v", name, suffix, keys)
				}
			}
		}
		q.Erased = 1 << 15
		if core.Validate(q) == nil {
			t.Errorf("%s: accepted an unknown erased operation", name)
		}
	}
}
