package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const openFixture = "../../testdata/conformance/m59_open"

// Compare compiled functions that return or receive a pointer beside an error
// with fresh and restored IR and both Lean definitions. A nil pointer is
// compared as a zero struct.
func TestNilResults(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name  string
		Args  []int64
		Out   []json.RawMessage
		Panic bool
	}
	shapes := map[string]struct {
		results []string
		null    []int
		panics  bool
		count   int
	}{
		"Forward": {results: []string{"account", "bool"}, null: []int{0}, count: 8},
		"Late":    {results: []string{"account", "account", "bool"}, null: []int{1}, count: 8},
		"Must":    {results: []string{"account"}, panics: true, count: 8},
		"Open":    {results: []string{"account", "bool"}, null: []int{0}, count: 8},
		"Pay":     {results: []string{"int", "int"}, count: 192},
		"Reserve": {results: []string{"account", "bool"}, null: []int{0}, count: 48},
		"Spend":   {results: []string{"bool"}, count: 48},
		"Swapped": {results: []string{"int"}, count: 8},
		"Works":   {results: []string{"bool"}, count: 8},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, openFixture, "TestNativeOpen")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("open/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, openFixture, ".", name)
					if !slices.Equal(p.NilResults, shape.null) {
						t.Fatalf("nil results %v, want %v", p.NilResults, shape.null)
					}
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var results []string
						input := ""
						for _, a := range r.Args {
							args = append(args, coreWord("int", []uint64{uint64(a)}))
							input += " " + leanWord("int", []uint64{uint64(a)})
						}
						for i, out := range r.Out {
							if shape.results[i] != "account" {
								var cells []uint64
								if err := json.Unmarshal(out, &cells); err != nil {
									t.Fatal(err)
								}
								want = append(want, coreWord(shape.results[i], cells))
								results = append(results, leanWord(shape.results[i], cells))
								continue
							}
							var cells [][]uint64
							if err := json.Unmarshal(out, &cells); err != nil || len(cells) != 2 {
								t.Fatalf("%s: %v", out, err)
							}
							want = append(want, core.Value{Fields: []core.Value{coreWord("int", cells[0]), coreWord("list", cells[1])}})
							results = append(results, fmt.Sprintf("⟨%s,%s⟩", leanWord("int", cells[0]), leanWord("list", cells[1])))
						}
						output := "(" + strings.Join(results, ",") + ")"
						if shape.panics {
							output = "(.done " + output + ")"
						}
						if r.Panic {
							output = ".panic"
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if err != nil {
								t.Fatalf("%s%s: %v", name, input, err)
							}
							if r.Panic {
								if got.Status != core.Panicked || errors.Is(got.Cause, core.ErrBounds) {
									t.Fatalf("%s%s: got %+v, want a panic", name, input, got)
								}
							} else if got.Status != core.Returned || !reflect.DeepEqual(got.Results, want) {
								t.Fatalf("%s%s: got %+v, want %+v", name, input, got, want)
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

func TestNilResultUses(t *testing.T) {
	const used, returned = "used where its error may be non-nil", "may be nil returned without an error"
	for name, want := range map[string]string{
		"Alone":     "may not point to a new struct",
		"Compared":  "unsupported use of the address of a local struct",
		"Copied":    used,
		"Dropped":   returned,
		"Early":     used,
		"First":     "may not point to a new struct",
		"Lost":      returned,
		"Maybe":     returned,
		"Mixed":     returned,
		"NilNil":    returned,
		"Other":     used,
		"Taken":     used,
		"Unchecked": used,
		"Written":   used,
		"Wrong":     used,
	} {
		if _, err := core.LoadMemory(openFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that returns nil without an error, or that
// uses a pointer on a path that has not checked its error.
func TestNilResultBoundary(t *testing.T) {
	const used, lost = "used where its error may be non-nil", "a returned struct loses a store or call"
	noError := &core.Expr{Op: "const", Type: "error.nonNil", Value: "false"}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"nil without an error": {"Open", lost, func(p *core.Program) { p.Entry.Yes.Values[1] = noError }},
		"nil with an unchecked error": {"Open", lost, func(p *core.Program) {
			p.Entry.No.Yes, p.Entry.No.No = p.Entry.No.No, p.Entry.No.Yes
		}},
		"undeclared nil": {"Open", lost, func(p *core.Program) { p.NilResults = nil }},
		"branches swapped": {"Swapped", used, func(p *core.Program) {
			p.Entry.Yes, p.Entry.No = p.Entry.No, p.Entry.Yes
		}},
		"comparison turned round": {"Spend", used, func(p *core.Program) { p.Entry.Cond.Op = "==" }},
		"no comparison":           {"Spend", used, func(p *core.Program) { p.Entry.Cond = &core.Expr{Op: "const", Type: "bool", Value: "false"} }},
		"used before the comparison": {"Swapped", used, func(p *core.Program) {
			p.Entry.Kind, p.Entry.Values, p.Entry.Cond, p.Entry.Yes, p.Entry.No = "return", p.Entry.Yes.Values, nil, nil, nil
		}},
		"other error":      {"Forward", used, func(p *core.Program) { p.Entry.Values[1] = noError }},
		"callee not nil":   {"Reserve", "", func(p *core.Program) { p.Callees[0].NilResults = nil }},
		"not a pointer":    {"Open", "invalid nil result 1", func(p *core.Program) { p.NilResults = []int{1} }},
		"repeated":         {"Open", "invalid nil result 0", func(p *core.Program) { p.NilResults = []int{0, 0} }},
		"without an error": {"Must", "nil results without an error", func(p *core.Program) { p.NilResults = []int{0} }},
		"no new structs":   {"Spend", "nil results without new structs", func(p *core.Program) { p.NilResults = []int{0} }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, openFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

func TestNilResultAssumption(t *testing.T) {
	for name, want := range map[string]string{"Open": core.NilResultsAssumption, "Must": core.NewStructsAssumption, "Spend": ""} {
		rules := core.ModelAssumptions([]*core.Program{evalLoad(t, openFixture, ".", name)})
		for _, a := range []string{core.NilResultsAssumption, core.NewStructsAssumption} {
			if got := strings.Contains(fmt.Sprint(rules), a); got != (a == want) {
				t.Errorf("%s: %v", name, rules)
			}
		}
	}
}
