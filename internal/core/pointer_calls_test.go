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

const pointersFixture = "../../testdata/conformance/m54_pointers"

// Compare compiled functions that call pointer methods through their inputs
// with fresh and restored IR and both Lean definitions. The observations cover
// nil pointers, two pointers to one struct and a panic after a write.
func TestPointerCalls(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name          string
		IDs           []uint64
		Before, After [][]uint64
		Args, Out     []uint64
		Text          []uint64
		Panic         bool
	}
	shapes := map[string]struct {
		results []string
		panics  bool
		count   int
	}{
		"Checked": {results: []string{"bool"}, count: 42},
		"Fresh":   {results: []string{"bool"}, count: 42},
		"Hand":    {results: []string{"bool", "bool"}, count: 30},
		"Late":    {results: []string{"int"}, panics: true, count: 70},
		"Move":    {results: []string{"bool", "int"}, count: 70},
		"Ratio":   {results: []string{"int"}, panics: true, count: 42},
		"Three":   {results: []string{"int"}, count: 64},
		"Undo":    {results: []string{"word"}, count: 42},
		"Value":   {results: []string{"int"}, count: 42},
	}
	value := func(a []uint64) core.Value {
		return core.Value{Fields: []core.Value{coreWord("int", a), {Fields: []core.Value{coreWord("int", a[1:]), coreWord("int", a[2:])}}, coreWord("word", a[3:]), coreWord("bool", a[4:]), coreWord("list", a[5:])}}
	}
	lean := func(a []uint64) string {
		return fmt.Sprintf("⟨%s,⟨%s,%s⟩,%s,%s,%s⟩", leanWord("int", a), leanWord("int", a[1:]), leanWord("int", a[2:]), leanWord("word", a[3:]), leanWord("bool", a[4:]), leanWord("list", a[5:]))
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, pointersFixture, "TestNativePointers")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("pointers/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, pointersFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args []core.Value
						var inputs, results, after []string
						for _, id := range r.IDs {
							args, inputs = append(args, core.Value{Word: id}), append(inputs, fmt.Sprint(id))
						}
						for _, a := range r.Before {
							args, inputs = append(args, value(a)), append(inputs, lean(a))
						}
						for i := range r.Args {
							args, inputs = append(args, coreWord("int", r.Args[i:])), append(inputs, leanWord("int", r.Args[i:]))
						}
						if name == "Hand" {
							args, inputs = append(args, coreWord("list", r.Text)), append(inputs, leanWord("list", r.Text))
						}
						want := core.Outcome{Status: core.Returned}
						for i := range r.Out {
							want.Results = append(want.Results, coreWord(shape.results[i], r.Out[i:]))
							results = append(results, leanWord(shape.results[i], r.Out[i:]))
						}
						for _, a := range r.After {
							want.PostState, after = append(want.PostState, value(a)), append(after, lean(a))
						}
						input, output := strings.Join(inputs, " "), "("+strings.Join(append(results, after...), ",")+")"
						if shape.panics {
							output = "(.done " + output + ")"
						}
						if r.Panic {
							output = "(.panic (" + strings.Join(after, ",") + "))"
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if err != nil {
								t.Fatalf("%s %s: %v", name, input, err)
							}
							if r.Panic != (got.Status == core.Panicked) || !reflect.DeepEqual(got.PostState, want.PostState) || !r.Panic && !reflect.DeepEqual(got.Results, want.Results) {
								t.Fatalf("%s %s: got %+v, want %+v", name, input, got, r)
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

func TestPointerCallUses(t *testing.T) {
	for name, want := range map[string]string{
		"Divided":   "method that can panic, loops or returns a slice or array called through a pointer input",
		"Drained":   "loops or returns a slice or array called through a pointer input",
		"Merged":    "unsupported argument of a pointer method",
		"Mixed":     "called next to a pointer method",
		"Part":      "escaping field address",
		"Repeated":  "in a function with a loop",
		"Unchecked": "called where its receiver can be nil",
		"Unordered": "Go does not order a field read",
	} {
		if _, err := core.LoadMemory(pointersFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// A read through one pointer and a call through another are unordered in one
// statement unless they can never meet.
func TestPointerCallOrder(t *testing.T) {
	enterProbeModule(t, `package probe
 type Cell struct{n,m int}
 func (c *Cell) Inc() int {c.n++;return c.n}
 func (c *Cell) N() int {return c.n}
 func same(a,b *Cell) int {if a==nil {return 0};return a.n+a.Inc()}
 func other(a,b *Cell) int {if a==nil||b==nil {return 0};return b.m+a.Inc()}
 func missing(a,b *Cell) int {if a==nil {return 0};return b.m+a.Inc()}
 func apart(a,b *Cell) int {if a==nil {return 0};return a.m+a.Inc()}
 func fresh(a,b *Cell) int {c:=&Cell{};if a==nil {return 0};return a.n+c.Inc()}
 func calls(a,b *Cell) int {if a==nil||b==nil {return 0};return a.Inc()+b.Inc()+a.N()}
 func chosen(a,b *Cell) int {if a==nil||b==nil {return 0};c:=a;if a.n>0 {c=b};return a.n+c.Inc()}
 func steps(a,b *Cell) int {if a==nil||b==nil {return 0};x:=b.n;return x+a.Inc()}
`)
	for name, ordered := range map[string]bool{"same": false, "other": false, "missing": false, "apart": true, "fresh": true, "calls": true, "chosen": false, "steps": true} {
		_, err := core.Load(".", ".", name)
		if ordered && err != nil || !ordered && (err == nil || !strings.Contains(err.Error(), "Go does not order")) {
			t.Errorf("%s: %v", name, err)
		}
	}
}

// A function with pointers can pass copies of strings and structs to functions
// that compute one scalar. Methods can also return errors and structs.
func TestPointerCallCopies(t *testing.T) {
	enterProbeModule(t, `package probe
 import "errors"
 type Cell struct{id string;n int}
 type Other struct{id string}
 func (c *Cell) Set(n int) error {if n<0 {return errors.New("negative")};c.n=n;return nil}
 func (c *Cell) Copy() Cell {return *c}
 func (c *Cell) List() []uint8 {return []uint8(c.id)}
 func is(c Cell,o Other) bool {return c.id==o.id}
 func deep(c Cell,id string) bool {return is(c,Other{id})}
 func two(c Cell) (int,bool) {return c.n,true}
 func pair(c Cell) bool {n,ok:=two(c);return ok&&n>0}
 func ratio(c Cell) int {return 6/c.n}
 func nested(c *Cell,id string) bool {if c==nil {return true};c.Set(3);return deep(*c,id)}
 func failed(c *Cell,n int) bool {return c!=nil&&c.Set(n)!=nil}
 func copied(c *Cell) int {if c==nil {return 0};d:=c.Copy();c.Set(d.n+1);return d.n}
 func listed(c *Cell) int {if c==nil {return 0};return len(c.List())}
 func paired(c *Cell) bool {return c!=nil&&pair(*c)}
 func divided(c *Cell) int {if c==nil {return 0};return ratio(*c)}
`)
	for name, want := range map[string]string{
		"nested": "", "failed": "", "copied": "",
		"listed": "returns a slice", "paired": "without a single scalar result", "divided": "can panic",
	} {
		p, err := core.LoadMemory(".", ".", name)
		if want != "" {
			if err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("%s: want %q, got %v", name, want, err)
			}
			continue
		}
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if _, abi, err := core.RenderWithInterface(p, "auto"); err != nil || !abi.ValidScalarHelpers() {
			t.Errorf("%s: invalid evidence: %v", name, err)
		}
	}
}

// Validate must reject serialized IR in which a method gets anything but the
// current contents behind its pointer, or in which its writes are lost.
func TestPointerCallBoundary(t *testing.T) {
	var each func(*core.Node, func(*core.Node))
	each = func(n *core.Node, change func(*core.Node)) {
		if n != nil {
			change(n)
			each(n.Yes, change)
			each(n.No, change)
		}
	}
	calls := func(p *core.Program, change func(*core.Node, int)) {
		each(p.Entry, func(n *core.Node) {
			for i := len(n.ReceiverStores) - 1; i >= 0; i-- {
				if n.ReceiverStores[i].Call {
					change(n, i)
				}
			}
		})
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"writes dropped": {"Checked", "loses what a method wrote", func(p *core.Program) {
			calls(p, func(n *core.Node, i int) { n.ReceiverStores[i].Value = n.Checks[0].Args[0] })
		}},
		"no log": {"Three", "something other than a local struct", func(p *core.Program) {
			each(p.Entry, func(n *core.Node) { n.ReceiverStores = nil })
		}},
		"old final snapshot": {"Checked", "loses a store or call", func(p *core.Program) {
			each(p.Entry, func(n *core.Node) {
				if n.Kind == "return" && !reflect.DeepEqual(n.Values[1], &core.Expr{Op: "arg", Type: p.Inputs[1], ID: 1}) {
					n.Values[1] = &core.Expr{Op: "arg", Type: p.Inputs[1], ID: 1}
				}
			})
		}},
		"direct store missing": {"Undo", "", func(p *core.Program) {
			each(p.Entry, func(n *core.Node) {
				n.ReceiverStores = slices.DeleteFunc(n.ReceiverStores, func(s core.ReceiverStore) bool { return !s.Call })
			})
		}},
		"other pointer": {"Move", "", func(p *core.Program) {
			calls(p, func(n *core.Node, i int) { n.ReceiverStores[i].Local = 3 - n.ReceiverStores[i].Local })
		}},
		"new struct without contents": {"Fresh", "does not start from a zero struct", func(p *core.Program) {
			each(p.Entry, func(n *core.Node) {
				if len(n.ReceiverStores) != 0 && !n.ReceiverStores[0].Call {
					n.ReceiverStores = n.ReceiverStores[1:]
				}
			})
		}},
		"no marker": {"Checked", "", func(p *core.Program) { p.Version = 44 }},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, pointersFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	// Two equal pointers share the first snapshot. No call may use the second.
	p, _ := replayModel(t, evalLoad(t, pointersFixture, ".", "Move"))
	shared := p.Entry.No.No.Yes // from is set, and to equals it
	if len(shared.ReceiverStores) == 0 {
		t.Fatal("no call behind equal pointers")
	}
	shared.ReceiverStores[0].Local = 2
	if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), "nil or a copy") {
		t.Fatalf("call through the second of two equal pointers: %v", err)
	}
}
