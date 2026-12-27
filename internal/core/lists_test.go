package core_test

import (
	"errors"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/lists"
)

// encodeValue writes a Go value for the evaluator and for Lean.
func encodeValue(v reflect.Value) (core.Value, string) {
	word := func(w uint64, lean string) (core.Value, string) { return core.Value{Word: w}, lean }
	switch v.Kind() {
	case reflect.Bool:
		return word(bitWord(v.Bool()), fmt.Sprint(v.Bool()))
	case reflect.String:
		return encodeValue(reflect.ValueOf([]byte(v.String())))
	case reflect.Struct:
		var out core.Value
		var fields []string
		for i := range v.NumField() {
			if v.Field(i).CanComplex() || v.Type().Field(i).Name == "Notes" && v.Type().Name() == "Ring" {
				continue // no model
			}
			x, lean := encodeValue(v.Field(i))
			out.Fields = append(out.Fields, x)
			fields = append(fields, lean)
		}
		return out, "⟨" + strings.Join(fields, ", ") + "⟩"
	case reflect.Slice, reflect.Array:
		var out core.Value
		elems := []string{}
		for i := range v.Len() {
			x, lean := encodeValue(v.Index(i))
			if v.Type().Elem().Kind() <= reflect.Uintptr && v.Type().Elem().Kind() != reflect.Bool {
				out.Slice = append(out.Slice, x.Word)
			} else {
				out.Fields = append(out.Fields, x)
			}
			elems = append(elems, lean)
		}
		open := "["
		if v.Kind() == reflect.Array {
			open = "#v["
		}
		return out, open + strings.Join(elems, ", ") + "]"
	case reflect.Pointer:
		linked := false
		for i := range v.Type().Elem().NumField() {
			linked = linked || v.Type().Elem().Field(i).Type == v.Type()
		}
		if v.IsNil() {
			if linked {
				return core.Value{Fields: make([]core.Value, 1)}, ".null"
			}
			x, lean := encodeValue(reflect.Zero(v.Type().Elem()))
			return core.Value{Fields: []core.Value{{}, x}}, "⟨false, " + lean + "⟩"
		}
		x, lean := encodeValue(v.Elem())
		if linked {
			lean = "(.of " + lean + ")"
		} else {
			lean = "⟨true, " + lean + "⟩"
		}
		return core.Value{Fields: []core.Value{{Word: 1}, x}}, lean
	case reflect.Map:
		entries, terms := mapEntries(v)
		return core.Value{Fields: entries}, "[" + strings.Join(terms, ", ") + "]"
	}
	if v.CanInt() {
		return word(uint64(v.Int()), fmt.Sprintf("(%d)", v.Int()))
	}
	return word(v.Uint(), fmt.Sprint(v.Uint()))
}

// sameValues compares results, where nil and empty slices are the same.
func sameValues(a, b []core.Value) bool {
	return slices.EqualFunc(a, b, func(x, y core.Value) bool {
		return x.Word == y.Word && slices.Equal(x.Slice, y.Slice) && sameValues(x.Fields, y.Fields)
	})
}

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that read slices of strings, Booleans and structs.
func TestListOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	names := [][]string{nil, {""}, {"a", "", "a\xff"}}
	sets := [][]bool{nil, {false}, {false, true}}
	items := [][]lists.Item{nil, {{}}, {
		{Name: "a", Cents: -3, Qty: 65535, Size: lists.Size{W: 20, H: 13}, Tags: [2]uint8{1, 2}, Notes: []uint8{7}},
		{Name: "", Cents: 1 << 30, Qty: 9, Size: lists.Size{W: 1, H: 255}, Tags: [2]uint8{3, 4}, Gone: true},
		{Name: "a\xff", Cents: 1 << 30, Qty: 5, Size: lists.Size{W: 3, H: 2}, Tags: [2]uint8{5, 255}, Notes: []uint8{8, 9}},
	}}
	indexes := []int{-1, 0, 1, 3}
	functions := map[string]any{
		"Contains": lists.Contains, "First": lists.First, "ByteAt": lists.ByteAt, "AnySet": lists.AnySet, "Total": lists.Total, "Area": lists.Area,
		"Tag": lists.Tag, "Note": lists.Note, "Named": lists.Named, "Fresh": lists.Fresh, "Shared": lists.Shared, "FirstNamed": lists.FirstNamed,
	}
	compareFunctions(t, "./testdata/lists", functions, func(typ reflect.Type) any {
		var all any
		switch typ.Kind() {
		case reflect.Int:
			all = indexes
		case reflect.String:
			all = []string{"", "a", "a\xff", "b"}
		default:
			switch typ.Elem().Kind() {
			case reflect.String:
				all = names
			case reflect.Bool:
				all = sets
			default:
				all = items
			}
		}
		return all
	})
}

// compareFunctions runs each compiled function with every combination of the
// inputs that samples lists for its parameter types.
func compareFunctions(t *testing.T, dir string, functions map[string]any, samples func(reflect.Type) any) {
	choices := func(typ reflect.Type) (out []reflect.Value) {
		all := reflect.ValueOf(samples(typ))
		for i := range all.Len() {
			out = append(out, all.Index(i).Convert(typ))
		}
		return out
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		for name, fn := range functions {
			t.Run(arch+"/"+name, func(t *testing.T) {
				t.Setenv("GOARCH", arch)
				p := evalLoad(t, dir, ".", name)
				if p.Bits != bits {
					t.Fatalf("unexpected width %d", p.Bits)
				}
				restored, model := replayModel(t, p)
				f := reflect.ValueOf(fn)
				// The callees come before the function itself.
				signature := model[strings.LastIndex(model, "\ndef implementation ")+1:]
				signature, _, _ = strings.Cut(signature, "\n")
				acyclic := !strings.Contains(signature, "(fuel : Nat)")
				optional := acyclic && strings.Contains(signature, ": Option ")
				total := acyclic && !optional && !strings.Contains(signature, ": Vergo.Outcome ")
				inputs := [][]reflect.Value{nil}
				for i := range f.Type().NumIn() {
					var next [][]reflect.Value
					for _, in := range inputs {
						for _, x := range choices(f.Type().In(i)) {
							next = append(next, append(in[:len(in):len(in)], x))
						}
					}
					inputs = next
				}
				var probes strings.Builder
				for _, in := range inputs {
					var args []core.Value
					lean := ""
					for _, x := range in {
						v, text := encodeValue(x)
						if x.Kind() == reflect.Map {
							v, text = mapInput(x)
						}
						args, lean = append(args, v), lean+" "+text
					}
					var want []core.Value
					var texts []string
					_, panics := native(func() uint64 {
						for _, x := range f.Call(in) {
							v, text := encodeValue(x)
							want, texts = append(want, v), append(texts, text)
						}
						return 0
					})
					result := strings.Join(texts, " ")
					if acyclic {
						result = "(" + strings.Join(texts, ", ") + ")"
					}
					if !total {
						result = ".done " + result
					}
					if panics {
						result = ".panic"
					}
					if optional {
						result = strings.NewReplacer(".panic", "none", ".done", "some").Replace(result)
					}
					fuel, hasMap := 0, returnsMap(f.Type())
					same := sameValues
					if hasMap {
						same = func(got, want []core.Value) bool { return sameResults(f.Type(), got, want) }
					}
					for _, q := range []*core.Program{p, restored} {
						var got []core.Value
						var err error
						for fuel = 0; ; fuel++ {
							if got, err = core.EvalFuel(q, args, fuel); !errors.Is(err, core.ErrFuel) {
								break
							}
						}
						if panics && !errors.Is(err, core.ErrInvalid) && !errors.Is(err, core.ErrPanic) || !panics && (err != nil || !same(got, want)) {
							t.Fatalf("%s%s: got %v, %v, want %s", name, lean, got, err, result)
						}
					}
					input := lean
					if !acyclic {
						input = fmt.Sprintf("%s %d", lean, fuel)
					}
					switch {
					case !hasMap || panics:
						oracleExample(&probes, input, result)
					case !acyclic:
						mapResultExample(&probes, f.Type(), input, ".done %s", " ", texts)
					case total:
						mapResultExample(&probes, f.Type(), input, "(%s)", ", ", texts)
					case optional:
						mapResultExample(&probes, f.Type(), input, "some (%s)", ", ", texts)
					default:
						mapResultExample(&probes, f.Type(), input, ".done (%s)", ", ", texts)
					}
					if acyclic {
						continue
					}
					if fuel != 0 {
						oracleExample(&probes, fmt.Sprintf("%s %d", lean, fuel-1), ".exhausted")
					}
				}
				// A long table takes Lean many steps to look up.
				examples := probes.String()
				if strings.Contains(model, "Vergo.Float") { // only the kernel computes the large powers of a float
					examples = strings.ReplaceAll(examples, "by decide\n", "by decide +kernel\n")
				}
				checkOracleLean(t, model, "set_option maxRecDepth 4096\n"+examples)
			})
		}
	}
}

// Elements must keep their values during the call, so nothing that could
// write one or keep its address is modeled.
func TestListBoundary(t *testing.T) {
	t.Setenv("GOWORK", "off")
	// The proof must name the field that it knows nothing about.
	p, err := core.Load("./testdata/lists", ".", "Total")
	if err != nil {
		t.Fatal(err)
	}
	assumptions := core.ModelAssumptions([]*core.Program{p})
	for key, want := range map[string]string{"skipped_fields.github.com/nickethier/vergo/internal/core/testdata/lists.Item": "Rate (complex128)", "slice_fields": "copy of its elements"} {
		if !strings.Contains(assumptions[key], want) {
			t.Errorf("%s: %q", key, assumptions[key])
		}
	}
	enterProbeModule(t, `package probe
type item struct { n int; tags [2]int }
type node struct { next []node; n int }
func (i *item) bump() { i.n++ }
func (i *item) add(xs []item) { i.n++; i.n += xs[0].n }
func (i *item) sum(xs []item) int { return i.n + xs[0].n }
func set(xs []string) { xs[0] = "" }
func setLoop(xs []bool) { for i := range xs { xs[i] = true } }
func setField(xs []item) int { xs[0].n = 1; return xs[0].n }
func setTag(xs []item) int { xs[0].tags[1] = 1; return xs[0].n }
func bump(xs []item) int { xs[0].bump(); return xs[0].n }
func address(xs []item) *item { return &xs[0] }
func result(xs []string) []string { return xs }
func grow(xs []string) []string { return append(xs[:0], "a") }
func part(xs []string) int { return len(xs[:1]) }
func isNil(xs []string) bool { return xs == nil }
func cyclic(xs []node) int { return xs[0].next[0].n }
func pointers(xs []*item) int { return xs[0].n }
func nested(xs [][]int) int { return xs[0][0] }
func complexes(xs []complex128) int { return len(xs) }
type priced struct { rate complex128; n int }
func (i item) sumPriced(xs []priced) int { return xs[0].n }
func rate(xs []priced) bool { return real(xs[0].rate) > 0 }
func same(xs []priced) bool { return xs[0] == xs[1] }
func carried(xs []item) int { var t item; for _, x := range xs { t.n += x.n }; return t.n }
type plain struct { n int }
func (p *plain) inc() { p.n++ }
func through(p *plain) int { if p == nil { return 0 }; p.inc(); return p.n }
func (p *plain) first(xs []plain) int { p.n++; return xs[0].n }
func beside(p *plain, xs []plain) int { if p == nil || len(xs) == 0 { return 0 }; p.inc(); return xs[0].n }
func besideCall(p *plain, xs []plain) int { if p == nil || len(xs) == 0 { return 0 }; return p.first(xs) }
func besideStore(p *plain, xs []plain) int { if p == nil || len(xs) == 0 { return 0 }; p.n = 1; return xs[0].n }
func besideNames(p *plain, xs []string) int { if p == nil { return 0 }; p.inc(); return len(xs) + p.n }
func swap(xs, ys []string, b bool) int { if b { xs = ys }; return len(xs) }
`)
	// A pointer can be written, but not beside a slice that may hold its target.
	for _, name := range []string{"item.sum", "item.sumPriced", "through", "result", "grow", "part", "carried"} {
		if _, err := core.Load(".", ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	for _, name := range []string{"item.add", "set", "setLoop", "setField", "setTag", "bump", "address", "isNil", "cyclic", "pointers", "nested", "complexes", "rate", "same", "plain.first", "beside", "besideCall", "besideStore", "besideNames"} {
		if _, err := core.LoadMemory(".", ".", name); err == nil {
			t.Errorf("%s: unexpectedly modeled", name)
		} else {
			t.Logf("%s: %v", name, err)
		}
	}
	// Choosing between two slices reads the same inputs.
	if p, err := core.Load(".", ".", "swap"); err == nil {
		list := func(n int) core.Value { return core.Value{Fields: make([]core.Value, n)} }
		if got, err := core.Eval(p, []core.Value{list(1), list(2), {Word: 1}}); err != nil || got[0].Word != 2 {
			t.Errorf("swap: %v, %v", got, err)
		}
	}
}

// Validation repeats the checks for IR that did not come from lowering.
func TestListForgedIR(t *testing.T) {
	t.Setenv("GOWORK", "off")
	arg := func() *core.Expr { return &core.Expr{Op: "arg", Type: "[]string"} }
	for name, forge := range map[string]func(*core.Program){
		"result": func(p *core.Program) {
			p.Results = []string{"[]string"}
			p.Entry = &core.Node{Kind: "return", Values: []*core.Expr{arg()}}
		},
		"slot":    func(p *core.Program) { p.Slots = append(p.Slots, "[]string") },
		"pointer": func(p *core.Program) { p.Inputs[0] = "[]error.nonNil" },
		"unknown": func(p *core.Program) { p.Inputs[0] = "[]record:missing" },
		"writer":  func(p *core.Program) { p.Writable = true },
		"store": func(p *core.Program) {
			zero := &core.Expr{Op: "const", Type: "int", Value: "0"}
			store := &core.Expr{Op: "store", Type: "[]string", Args: []*core.Expr{arg(), zero, {Op: "arg", Type: "string", ID: 1}}}
			p.Entry.Checks = append(p.Entry.Checks, store)
		},
		"unchecked": func(p *core.Program) {
			zero := &core.Expr{Op: "const", Type: "int", Value: "0"}
			read := &core.Expr{Op: "read", Type: "string", Args: []*core.Expr{arg(), zero}}
			p.Entry = &core.Node{Kind: "return", Values: []*core.Expr{{Op: "==", Type: "bool", Args: []*core.Expr{read, {Op: "arg", Type: "string", ID: 1}}}}}
			p.Step, p.Slots, p.Version = nil, nil, 1
		},
	} {
		p := evalLoad(t, "./testdata/lists", ".", "Contains")
		if err := core.Validate(p); err != nil {
			t.Fatal(err)
		}
		forge(p)
		if err := core.Validate(p); err == nil {
			t.Errorf("%s: accepted", name)
		} else {
			t.Logf("%s: %v", name, err)
		}
	}
}
