package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const methodsFixture = "../../testdata/conformance/m48_methods"

// methodShape describes how a rendered method takes its arguments and returns
// its results. Kinds are int, word, bool and list.
type methodShape struct {
	args, results []string
	writes        bool
	panics        bool
	// visits counts the loop visits of a call, including the last one.
	visits func(args, out [][]uint64, before [][]uint64) uint64
	count  int
}

func leanWord(kind string, cells []uint64) string {
	switch kind {
	case "int":
		return fmt.Sprintf("(%d)", int64(cells[0]))
	case "bool":
		return fmt.Sprint(cells[0] == 1)
	case "word":
		return fmt.Sprint(cells[0])
	}
	return "[" + strings.Trim(strings.ReplaceAll(fmt.Sprint(cells), " ", ","), "[]") + "]"
}

func coreWord(kind string, cells []uint64) core.Value {
	if kind == "list" {
		return core.Value{Slice: append([]uint64{}, cells...)}
	}
	return core.Value{Word: cells[0]}
}

// Compare compiled pointer methods that take arguments, loop, call other
// methods and return several results with fresh and restored IR and both Lean
// definitions.
func TestPointerMethods(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name          string
		Before, After [][]uint64
		Args          [][]uint64
		Out           []uint64
		Panic         bool
	}
	shapes := map[string]methodShape{
		"Set.Name":  {results: []string{"list"}, count: 4},
		"Set.Shape": {results: []string{"int", "bool"}, count: 4},
		"Set.Words": {results: []string{"list"}, count: 4},
		"Set.Has":   {args: []string{"int"}, results: []string{"bool"}, panics: true, count: 36},
		"Set.Load":  {args: []string{"list"}, writes: true, count: 8},
		"Set.Sum": {results: []string{"word"}, count: 4, visits: func(_, _, before [][]uint64) uint64 {
			return uint64(len(before[0])) + 1
		}},
		"Set.Matches": {args: []string{"int"}, results: []string{"int"}, count: 16, visits: func(args, _, _ [][]uint64) uint64 {
			return uint64(max(int64(args[0][0]), 0)) + 1
		}},
		"Counter.AddTwice": {args: []string{"int", "word"}, results: []string{"word"}, writes: true, panics: true, count: 12},
		"Counter.Order":    {args: []string{"int"}, results: []string{"int", "int"}, writes: true, count: 9},
		"Counter.Rename":   {args: []string{"list"}, results: []string{"bool"}, writes: true, count: 6},
		"Counter.FillTo": {args: []string{"int"}, results: []string{"int"}, writes: true, count: 9, visits: func(_, out, _ [][]uint64) uint64 {
			return out[0][0] + 1
		}},
		"Counter.Reset": {writes: true, count: 3, visits: func(_, _, _ [][]uint64) uint64 { return 5 }},
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, methodsFixture, "TestNativeMethods")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("methods/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			state := func(name string, s [][]uint64) (core.Value, string) {
				prefix := ""
				if strings.HasPrefix(name, "Counter.") {
					prefix = "#v"
				}
				return core.Value{Fields: []core.Value{coreWord("list", s[0]), coreWord("int", s[1]), coreWord("list", s[2])}},
					fmt.Sprintf("⟨%s%s,%s,%s⟩", prefix, leanWord("list", s[0]), leanWord("int", s[1]), leanWord("list", s[2]))
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, methodsFixture, ".", name)
					if p.WritableReceiver != shape.writes || p.ReadOnlyReceiver == shape.writes {
						t.Fatalf("wrong receiver effect: %+v", p.BoundaryDomain())
					}
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						before, lean := state(name, r.Before)
						after, leanAfter := state(name, r.After)
						args, input := []core.Value{before}, " "+lean
						for i, kind := range shape.args {
							args = append(args, coreWord(kind, r.Args[i]))
							input += " " + leanWord(kind, r.Args[i])
						}
						// Out holds one word for each scalar, or the elements of a list.
						out := make([][]uint64, len(shape.results))
						var want []core.Value
						var results []string
						for i, kind := range shape.results {
							out[i] = r.Out
							if kind != "list" && !r.Panic {
								out[i] = r.Out[i : i+1]
							}
							if !r.Panic {
								want = append(want, coreWord(kind, out[i]))
								results = append(results, leanWord(kind, out[i]))
							}
						}
						if shape.writes {
							want, results = append(want, after), append(results, leanAfter)
						} else if !reflect.DeepEqual(r.Before, r.After) {
							t.Fatal("a reading method changed its receiver")
						}
						output := "(" + strings.Join(results, ",") + ")"
						if shape.panics {
							output = "(.done " + output + ")"
						}
						fuel := 0
						if shape.visits != nil {
							fuel = int(shape.visits(r.Args, out, r.Before))
							input = fmt.Sprintf("%s %d", input, fuel)
							output = "(.done " + strings.Join(results, " ") + ")"
						}
						if r.Panic {
							output = ".panic"
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if shape.visits != nil {
								if short, err := core.ExecuteFuel(p, args, fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s%s: got %+v %v with too little fuel", name, input, short, err)
								}
								got, err = core.ExecuteFuel(p, args, fuel)
							}
							if err != nil {
								t.Fatalf("%s%s: %v", name, input, err)
							}
							if r.Panic {
								if got.Status != core.Panicked || !errors.Is(got.Cause, core.ErrBounds) {
									t.Fatalf("%s%s: got %+v, want a panic", name, input, got)
								}
							} else if got.Status != core.Returned || !reflect.DeepEqual(slices.Concat(got.Results, got.PostState), want) {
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

func TestPointerMethodUses(t *testing.T) {
	const own = "receiver passed to something other than its own method"
	const unordered = "Go does not order a field read"
	for name, want := range map[string]string{
		"Counter.Alias":   unordered,
		"Counter.Clear":   "writable callee must borrow",
		"Counter.Copied":  unordered,
		"Counter.Defer":   "unsupported writable receiver use",
		"Counter.Down":    "recursive call",
		"Counter.Grow":    unordered,
		"Counter.Later":   "unsupported writable receiver use",
		"Counter.Mix":     "call stores an array that a slice may share",
		"Counter.Nested":  unordered,
		"Counter.Other":   "unsupported local storage",
		"Counter.Pair":    unordered,
		"Counter.Plus":    unordered,
		"Counter.Replace": "unsupported writable receiver use",
		"Set.Address":     "receiver field address escapes",
		"Set.Bound":       "unsupported receiver use",
		"Set.Nil":         "unsupported receiver use",
		"Set.PokeAny":     "store to read-only slice",
		"Set.Twin":        own,
	} {
		if _, err := core.LoadMemory(methodsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that calls a method on another state,
// loses what a method wrote, or loops over a stale receiver.
func TestPointerMethodBoundary(t *testing.T) {
	const counter = "record:example.org/vergo/conformance/m48.Counter"
	arg := &core.Expr{Op: "arg", Type: counter}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"call on an old state": {"Counter.AddTwice", "not the state left by a call", func(p *core.Program) {
			replaceExpr(p, func(e *core.Expr) bool { return e.Op == "call" && e.Site == 1 }, func(e *core.Expr) { e.Args[0] = arg })
		}},
		"lost call": {"Counter.AddTwice", "not the state left by a call", func(p *core.Program) {
			p.Entry.ReceiverStores = p.Entry.ReceiverStores[1:]
		}},
		"lost last write": {"Counter.AddTwice", "its writes were lost", func(p *core.Program) {
			p.Entry.ReceiverStores = p.Entry.ReceiverStores[:2]
		}},
		"call entry without a call": {"Counter.Rename", "not the state left by a call", func(p *core.Program) {
			n := p.Entry.No
			n.ReceiverStores = []core.ReceiverStore{{Value: n.Values[1], Call: true}}
		}},
		"writer marked as a reader": {"Counter.AddTwice", "unsupported combination", func(p *core.Program) {
			p.WritableReceiver, p.ReadOnlyReceiver = false, true
		}},
		"shared array written by a call": {"Counter.AddTwice", "not the state left by a call", func(p *core.Program) {
			p.Inputs = append(p.Inputs, "[]uint16")
		}},
		"shared array written in a loop": {"Counter.Reset", "changes an array that a slice may share", func(p *core.Program) {
			p.Inputs = append(p.Inputs, "[]uint16")
		}},
		"loop over the first state": {"Counter.FillTo", "stores disagree with final snapshot", func(p *core.Program) {
			n := p.Step
			for n.Kind == "branch" {
				n = n.No
			}
			n.Values[len(n.Values)-1] = arg
		}},
		"receiver not carried": {"Counter.FillTo", "expected 1 operands, got 2", func(p *core.Program) {
			p.Slots = p.Slots[:len(p.Slots)-1]
		}},
		"loop writes without a marker": {"Counter.Reset", "stores require branch-local logging", func(p *core.Program) {
			for id, r := range p.Records {
				r.Skipped = nil
				p.Records[id] = r
			}
			p.WritableReceiver = false
		}},
		"reader given another receiver": {"Set.Has", "original receiver", func(p *core.Program) {
			set := core.Expr{Op: "struct", Type: p.Inputs[0]}
			for i, f := range p.Records[p.Inputs[0]].Fields {
				set.Args = append(set.Args, &core.Expr{Op: "field", Type: f.Type, ID: i, Args: []*core.Expr{{Op: "arg", Type: p.Inputs[0]}}})
			}
			replaceExpr(p, func(e *core.Expr) bool { return e.Op == "call" && e.ID == 0 }, func(e *core.Expr) { e.Args[0] = &set })
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, methodsFixture, ".", tc.load))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	// A caller lists the assumptions of every method it reaches.
	rules := core.ModelAssumptions([]*core.Program{evalLoad(t, methodsFixture, ".", "Counter.AddTwice")})
	for _, key := range []string{core.WritableReceiverAssumptionKey, "receiver_panic", "skipped_fields.example.org/vergo/conformance/m48.Counter"} {
		if rules[key] == "" {
			t.Errorf("missing %s in %v", key, slices.Sorted(maps.Keys(rules)))
		}
	}
	// A method that writes can call one that only reads the same receiver.
	p := evalLoad(t, methodsFixture, ".", "Counter.FillTo")
	_, boundary, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if err := core.CheckBoundaryAssumptions([]core.RenderInterface{boundary}, core.ModelAssumptions([]*core.Program{p})); err != nil {
		t.Error(err)
	}
}

// replaceExpr applies change to every matching expression of the entry and step.
func replaceExpr(p *core.Program, match func(*core.Expr) bool, change func(*core.Expr)) {
	seen := map[*core.Expr]bool{}
	var expr func(*core.Expr)
	expr = func(e *core.Expr) {
		if e == nil || seen[e] {
			return
		}
		seen[e] = true
		for _, a := range e.Args {
			expr(a)
		}
		if match(e) {
			change(e)
		}
	}
	var node func(*core.Node)
	node = func(n *core.Node) {
		if n == nil {
			return
		}
		for _, e := range slices.Concat(n.Checks, n.Values, []*core.Expr{n.Cond}) {
			expr(e)
		}
		for _, s := range n.ReceiverStores {
			expr(s.Value)
		}
		node(n.Yes)
		node(n.No)
	}
	node(p.Entry)
	node(p.Step)
}
