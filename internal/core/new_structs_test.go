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

const newFixture = "../../testdata/conformance/m57_new"

// Compare compiled functions that return or receive a pointer to a new struct
// with fresh and restored IR and both Lean definitions. A pointer result is
// compared by the struct behind it.
func TestNewStructs(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name  string
		Args  []uint64
		Out   []json.RawMessage
		Panic bool
	}
	structs := map[string][]string{"account": {"int", "array", "list"}, "buffer": {"list", "int"}}
	shapes := map[string]struct {
		results []string
		fresh   []int
		slice   bool
		panics  bool
		count   int
	}{
		"Apart":   {results: []string{"int", "int"}, count: 42},
		"Copied":  {results: []string{"int", "int"}, panics: true, count: 42},
		"First":   {results: []string{"word"}, slice: true, panics: true, count: 3},
		"Forward": {results: []string{"account", "account", "bool"}, fresh: []int{0, 1}, count: 42},
		"New":     {results: []string{"account"}, fresh: []int{0}, count: 6},
		"Open":    {results: []string{"account"}, fresh: []int{0}, panics: true, count: 24},
		"Spend":   {results: []string{"bool"}, count: 42},
		"Split":   {results: []string{"account", "account", "bool"}, fresh: []int{0, 1}, count: 42},
		"Wrap":    {results: []string{"buffer"}, fresh: []int{0}, slice: true, count: 3},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, newFixture, "TestNativeNew")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("fresh/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, newFixture, ".", name)
					if !slices.Equal(p.NewResults, shape.fresh) {
						t.Fatalf("new results %v, want %v", p.NewResults, shape.fresh)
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
						if shape.slice {
							args = append(args, coreWord("list", r.Args))
							input = " " + leanWord("list", r.Args)
						} else {
							for i := range r.Args {
								args = append(args, coreWord("int", r.Args[i:]))
								input += " " + leanWord("int", r.Args[i:])
							}
						}
						for i, out := range r.Out {
							fields, ok := structs[shape.results[i]]
							if !ok {
								var cells []uint64
								if err := json.Unmarshal(out, &cells); err != nil {
									t.Fatal(err)
								}
								want = append(want, coreWord(shape.results[i], cells))
								results = append(results, leanWord(shape.results[i], cells))
								continue
							}
							var cells [][]uint64
							if err := json.Unmarshal(out, &cells); err != nil || len(cells) != len(fields) {
								t.Fatalf("%s: %v", out, err)
							}
							var value core.Value
							var text []string
							for j, kind := range fields {
								if kind == "array" {
									value.Fields = append(value.Fields, coreWord("list", cells[j]))
									text = append(text, "#v"+leanWord("list", cells[j]))
									continue
								}
								value.Fields = append(value.Fields, coreWord(kind, cells[j]))
								text = append(text, leanWord(kind, cells[j]))
							}
							want = append(want, value)
							results = append(results, "⟨"+strings.Join(text, ",")+"⟩")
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
								if got.Status != core.Panicked || !errors.Is(got.Cause, core.ErrBounds) {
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

func TestNewStructUses(t *testing.T) {
	const pointer = "which may not point to a new struct"
	for name, want := range map[string]string{
		"Account.Clone": "unsupported result",
		"Applied":       "unsupported callback",
		"Beside":        "unsupported",
		"Boxed":         "unsupported result",
		"Called":        "unsupported argument",
		"Captured":      pointer,
		"Compared":      "unsupported use of the address of a local struct",
		"Deferred":      pointer,
		"Dispatched":    "expected a scalar record",
		"Either":        pointer,
		"Filled":        "loop header",
		"Global":        pointer,
		"Kept":          "address of a local struct is stored",
		"Looped":        "pointer to a local struct used in a function with a loop",
		"Maybe":         pointer,
		"Part":          "unsupported result",
		"Second":        "passed to something other than its own method",
		"Tagged":        "is not modeled",
		"Tested":        "unsupported use of the address of a local struct",
		"Twice":         "address of a local struct returned twice",
		"Unordered":     "Go does not order a field read",
	} {
		if _, err := core.Load(newFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that returns anything but the final
// contents of a struct, or that starts two structs from one result.
func TestNewStructBoundary(t *testing.T) {
	log := func(p *core.Program, match func(core.ReceiverStore) bool) int {
		i := slices.IndexFunc(p.Entry.ReceiverStores, match)
		if i < 0 {
			t.Fatal("nothing to change in the log")
		}
		return i
	}
	first := func(local int) func(core.ReceiverStore) bool {
		return func(s core.ReceiverStore) bool { return s.Local == local }
	}
	last := func(p *core.Program) { p.Entry.ReceiverStores = p.Entry.ReceiverStores[:len(p.Entry.ReceiverStores)-1] }
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"lost last write": {"Open", "a returned struct loses a store or call", last},
		"old contents": {"Open", "a returned struct loses a store or call", func(p *core.Program) {
			p.Entry.Values[0] = p.Entry.ReceiverStores[0].Value
		}},
		"one struct twice": {"Split", "a returned struct loses a store or call", func(p *core.Program) {
			p.Entry.Values[1] = p.Entry.Values[0]
		}},
		"one start for two structs": {"Split", "does not start from", func(p *core.Program) {
			a, b := log(p, first(1)), log(p, first(2))
			p.Entry.ReceiverStores[b].Value = p.Entry.ReceiverStores[a].Value
		}},
		"start left out": {"Split", "does not start from", func(p *core.Program) {
			i := log(p, first(1))
			p.Entry.ReceiverStores = slices.Delete(p.Entry.ReceiverStores, i, i+1)
		}},
		"caller gets old contents": {"Spend", "loses what a method wrote", func(p *core.Program) {
			for i, s := range p.Entry.ReceiverStores {
				if s.Call {
					p.Entry.ReceiverStores[i].Value = p.Entry.ReceiverStores[0].Value
				}
			}
		}},
		"no log":       {"Wrap", "a returned struct loses a store or call", func(p *core.Program) { p.Entry.ReceiverStores = nil }},
		"no marker":    {"New", "new structs returned without a log", func(p *core.Program) { p.Version = 1 }},
		"out of range": {"New", "invalid new struct result 1", func(p *core.Program) { p.NewResults = []int{1} }},
		"negative":     {"New", "invalid new struct result -1", func(p *core.Program) { p.NewResults = []int{-1} }},
		"repeated":     {"Split", "invalid new struct result 0", func(p *core.Program) { p.NewResults = []int{0, 0} }},
		"not a struct": {"Split", "new struct result 2 is not a struct", func(p *core.Program) { p.NewResults = []int{0, 1, 2} }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, newFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

// The report states what a pointer result means only for the functions that a
// user selected, because a caller in the model never sees the address.
func TestNewStructAssumption(t *testing.T) {
	for name, want := range map[string]bool{"New": true, "Forward": true, "Spend": false, "Copied": false} {
		rules := core.ModelAssumptions([]*core.Program{evalLoad(t, newFixture, ".", name)})
		if got := fmt.Sprint(rules); strings.Contains(got, core.NewStructsAssumption) != want {
			t.Errorf("%s: %s", name, got)
		}
	}
}
