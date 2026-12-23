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

const localsFixture = "../../testdata/conformance/m49_locals"

// Compare compiled functions that call pointer methods on their own structs
// with fresh and restored IR and both Lean definitions.
func TestLocalStructs(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name      string
		Accounts  [][][]uint64
		Args, Out []uint64
		Panic     bool
	}
	shapes := map[string]struct {
		results []string
		panics  bool
		count   int
	}{
		"Copy":    {results: []string{"int", "int"}, count: 24},
		"Move":    {results: []string{"int", "int"}, panics: true, count: 72},
		"Ordered": {results: []string{"bool"}, count: 32},
		"Settle":  {results: []string{"int"}, panics: true, count: 72},
		"Slot":    {results: []string{"word"}, panics: true, count: 12},
		"Spend":   {results: []string{"int", "bool"}, count: 96},
		"Through": {results: []string{"int"}, count: 4},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, localsFixture, "TestNativeLocals")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("locals/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, localsFixture, ".", name)
					if p.WritableReceiver || p.ReadOnlyReceiver {
						t.Fatal("a function has no receiver")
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
						for _, a := range r.Accounts {
							args = append(args, core.Value{Fields: []core.Value{coreWord("int", a[0]), coreWord("list", a[1]), coreWord("list", a[2])}})
							input += fmt.Sprintf(" ⟨%s,#v%s,%s⟩", leanWord("int", a[0]), leanWord("list", a[1]), leanWord("list", a[2]))
						}
						for i := range r.Args {
							args = append(args, coreWord("int", r.Args[i:]))
							input += " " + leanWord("int", r.Args[i:])
						}
						for i := range r.Out {
							want = append(want, coreWord(shape.results[i], r.Out[i:]))
							results = append(results, leanWord(shape.results[i], r.Out[i:]))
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

func TestLocalStructUses(t *testing.T) {
	for name, want := range map[string]string{
		"Captured":  "expected acyclic scalar capture",
		"Cleared":   "method with a loop called on a local struct",
		"Deferred":  "unsupported local storage",
		"Either":    "unsupported local storage",
		"Field":     "address of a field in a local struct",
		"Kept":      "address of a local struct is stored",
		"Looped":    "loop header",
		"Mapped":    "unsupported local map context",
		"Returned":  "unsupported result",
		"Second":    "unsupported local storage",
		"Self":      "unsupported local storage",
		"Unordered": "Go does not order a field read",
	} {
		if _, err := core.Load(localsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR in which a method gets anything but the
// current contents of a struct.
func TestLocalStructBoundary(t *testing.T) {
	call := func(site int) func(*core.Expr) bool {
		return func(e *core.Expr) bool { return e.Op == "call" && e.Site == site }
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"call on old contents": {"Spend", "calls a method on other contents", func(p *core.Program) {
			var first *core.Expr
			replaceExpr(p, call(0), func(e *core.Expr) { first = e.Args[0] })
			replaceExpr(p, call(1), func(e *core.Expr) { e.Args[0] = first })
		}},
		"reader gets old contents": {"Spend", "calls a method on other contents", func(p *core.Program) {
			var first *core.Expr
			replaceExpr(p, call(0), func(e *core.Expr) { first = e.Args[0] })
			replaceExpr(p, call(2), func(e *core.Expr) { e.Args[0] = first })
		}},
		"lost call": {"Spend", "loses what a method wrote", func(p *core.Program) {
			n := p.Entry
			i := slices.IndexFunc(n.ReceiverStores, func(s core.ReceiverStore) bool { return s.Call })
			n.ReceiverStores = slices.Delete(n.ReceiverStores, i, i+1)
		}},
		"lost last call": {"Spend", "something other than a local struct", func(p *core.Program) {
			p.Entry.ReceiverStores = p.Entry.ReceiverStores[:len(p.Entry.ReceiverStores)-1]
		}},
		"writes dropped": {"Spend", "loses what a method wrote", func(p *core.Program) {
			n := p.Entry
			i := slices.IndexFunc(n.ReceiverStores, func(s core.ReceiverStore) bool { return s.Call })
			n.ReceiverStores[i].Value = n.ReceiverStores[i-1].Value
		}},
		"no log": {"Spend", "something other than a local struct", func(p *core.Program) { p.Entry.ReceiverStores = nil }},
		"lost store": {"Slot", "calls a method on other contents", func(p *core.Program) {
			n := p.Entry
			i := slices.IndexFunc(n.ReceiverStores, func(s core.ReceiverStore) bool { return len(s.Path) != 0 })
			n.ReceiverStores = slices.Delete(n.ReceiverStores, i, i+1)
		}},
		"two structs confused": {"Copy", "calls a method on other contents", func(p *core.Program) {
			n := p.Entry
			i := slices.IndexFunc(n.ReceiverStores, func(s core.ReceiverStore) bool { return s.Call })
			n.ReceiverStores[i].Local = 3 - n.ReceiverStores[i].Local
		}},
		"unknown contents at the start": {"Copy", "does not start from a zero struct", func(p *core.Program) {
			p.Entry.ReceiverStores = p.Entry.ReceiverStores[1:]
		}},
		"number out of range": {"Copy", "is malformed", func(p *core.Program) { p.Entry.ReceiverStores[0].Local = -1 }},
		"huge number":         {"Copy", "is malformed", func(p *core.Program) { p.Entry.ReceiverStores[0].Local = 1 << 40 }},
		"invalid path": {"Slot", "has an invalid path", func(p *core.Program) {
			for i, s := range p.Entry.ReceiverStores {
				if len(s.Path) != 0 {
					p.Entry.ReceiverStores[i].Path = []int{9}
				}
			}
		}},
		"no marker": {"Spend", "", func(p *core.Program) { p.Version = 1 }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, localsFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	// The function meets what each method assumes about its receiver.
	rules := core.ModelAssumptions([]*core.Program{evalLoad(t, localsFixture, ".", "Slot")})
	if len(rules) != 0 {
		t.Errorf("unexpected assumptions %v", rules)
	}
}
