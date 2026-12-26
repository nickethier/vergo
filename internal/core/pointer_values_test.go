package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const configFixture = "../../testdata/conformance/m73_config"

// pointerTree is a Go value as TestNativeConfig prints it. The struct under a
// nil pointer only gives its shape.
type pointerTree struct {
	Bool    *bool
	Int     *string
	Text    *string
	List    []string
	Nil, To *pointerTree
	Fields  []pointerTree
	Items   []pointerTree
	Kind    *int // of an interface, with a value for each type that it can hold
	Alts    []pointerTree
	Any     *pointerTree // means nothing, so only the shape of the value counts
}

func (x pointerTree) word() uint64 {
	n, _ := strconv.ParseInt(*x.Int, 10, 64)
	return uint64(n)
}

// input returns the value that the model gets. The struct behind a nil pointer
// holds junk, so that the results show whether anything reads it.
func (x pointerTree) input(junk bool) core.Value {
	switch {
	case x.Any != nil:
		return x.Any.input(true)
	case x.Bool != nil && (junk || *x.Bool):
		return core.Value{Word: 1}
	case x.Bool != nil:
		return core.Value{}
	case x.Int != nil && junk:
		return core.Value{Word: 77}
	case x.Int != nil:
		return core.Value{Word: x.word()}
	case x.Text != nil && junk:
		return core.Value{Slice: []uint64{106}}
	case x.Text != nil:
		out := core.Value{Slice: []uint64{}}
		for _, c := range []byte(*x.Text) {
			out.Slice = append(out.Slice, uint64(c))
		}
		return out
	case x.List != nil:
		out := core.Value{Slice: []uint64{}}
		if junk {
			out.Slice = append(out.Slice, 7)
		}
		for _, n := range x.List {
			out.Slice = append(out.Slice, pointerTree{Int: &n}.word())
		}
		return out
	case x.Nil != nil:
		return core.Value{Fields: []core.Value{{}, x.Nil.input(true)}}
	case x.To != nil:
		return core.Value{Fields: []core.Value{{Word: 1}, x.To.input(junk)}}
	}
	if x.Kind != nil {
		// The values of the other types mean nothing.
		out := core.Value{Fields: []core.Value{{Word: uint64(*x.Kind)}}}
		for i, alt := range x.Alts {
			out.Fields = append(out.Fields, alt.input(junk || i+1 != *x.Kind))
		}
		return out
	}
	out := core.Value{}
	if x.Items != nil {
		out.Fields = []core.Value{}
	}
	for _, f := range slices.Concat(x.Fields, x.Items) {
		out.Fields = append(out.Fields, f.input(junk))
	}
	return out
}

// lean writes v in Lean and reports whether it stands for x. Any struct may be
// behind a nil pointer.
func (x pointerTree) lean(v core.Value, any bool) (string, bool) {
	switch {
	case x.Any != nil:
		return x.Any.lean(v, true)
	case x.Bool != nil:
		return strconv.FormatBool(v.Word == 1), any || *x.Bool == (v.Word == 1)
	case x.Int != nil:
		return leanWord("int", []uint64{v.Word}), any || x.word() == v.Word
	case x.Text != nil:
		return leanWord("list", v.Slice), any || slices.Equal(x.input(false).Slice, v.Slice)
	case x.List != nil:
		out := make([]string, len(v.Slice))
		for i, n := range v.Slice {
			out[i] = leanWord("int", []uint64{n})
		}
		return "[" + strings.Join(out, ",") + "]", any || slices.Equal(x.input(false).Slice, v.Slice)
	}
	if x.Kind != nil {
		same := any || v.Fields[0].Word == uint64(*x.Kind)
		parts := []string{strconv.FormatUint(v.Fields[0].Word, 10)}
		for i, alt := range x.Alts {
			text, equal := alt.lean(v.Fields[i+1], any || i+1 != *x.Kind)
			parts, same = append(parts, text), same && equal
		}
		return "⟨" + strings.Join(parts, ",") + "⟩", same
	}
	fields := x.Fields
	ok := true
	if p := cmpPointer(x); p != nil {
		set := x.To != nil
		flag := v.Fields[0].Word == 1
		value, same := p.lean(v.Fields[1], any || !set)
		return fmt.Sprintf("⟨%v,%s⟩", flag, value), same && (any || flag == set)
	}
	brackets := [2]string{"⟨", "⟩"}
	if x.Items != nil {
		fields, brackets = x.Items, [2]string{"[", "]"}
	}
	parts := make([]string, len(fields))
	for i, f := range fields {
		var same bool
		parts[i], same = f.lean(v.Fields[i], any)
		ok = ok && same
	}
	return brackets[0] + strings.Join(parts, ",") + brackets[1], ok && len(v.Fields) == len(fields)
}

func cmpPointer(x pointerTree) *pointerTree {
	if x.Nil != nil {
		return x.Nil
	}
	return x.To
}

type pointerShape struct{ kind, count int }

// What a function that reads through pointers can do.
const (
	pointerTotal = iota
	pointerPanics
	pointerLoops
)

// Compare compiled functions that read through pointers with fresh and restored
// IR and both Lean definitions.
func TestPointerValues(t *testing.T) {
	checkPointerValues(t, configFixture, "TestNativeConfig", "config", map[string]pointerShape{
		"Built":           {pointerTotal, 5},
		"Busy":            {pointerLoops, 6},
		"FirstMax":        {pointerPanics, 6},
		"Known":           {pointerLoops, 6},
		"Present":         {pointerLoops, 6},
		"Listed":          {pointerTotal, 5},
		"Leaf":            {pointerTotal, 5},
		"Next":            {pointerTotal, 5},
		"Unchecked":       {pointerPanics, 5},
		"ByValue":         {pointerTotal, 30},
		"Clamp":           {pointerTotal, 35},
		"Config.GetLimit": {pointerTotal, 7},
		"Config.GetN":     {pointerTotal, 7},
		"Copy":            {pointerTotal, 5},
		"Counted":         {pointerTotal, 5},
		"Default":         {pointerTotal, 35},
		"Either":          {pointerTotal, 25},
		"Late":            {pointerPanics, 7},
		"Limit.GetMax":    {pointerTotal, 5},
		"Max":             {pointerTotal, 7},
		"Maybe":           {pointerTotal, 5},
		"Spare":           {pointerPanics, 7},
		"Strict":          {pointerPanics, 7},
		"Total":           {pointerLoops, 7},
		"Unguarded":       {pointerLoops, 35},
		"Unit":            {pointerTotal, 5},
		"Updated":         {pointerTotal, 5},
		"Within":          {pointerTotal, 35},
	}, "Counted", "Updated")
}

// checkPointerValues compares what a native test prints after prefix. The
// functions in older have a model without pointers as values.
func checkPointerValues(t *testing.T, fixture, native, prefix string, shapes map[string]pointerShape, older ...string) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name      string
		Args, Out []pointerTree
		Panic     bool
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, fixture, native)), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("%s/%d ", prefix, bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for _, name := range slices.Sorted(maps.Keys(rows)) {
				if shapes[name].count == 0 {
					t.Errorf("%s is not listed", name)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					if p.BoundaryDomain().PointerValues == slices.Contains(older, name) {
						t.Fatal("wrong model for pointers")
					}
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count {
						t.Fatalf("%d observations", len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args []core.Value
						input := ""
						for _, a := range r.Args {
							v := a.input(false)
							text, _ := a.lean(v, true)
							args, input = append(args, v), input+" "+text
						}
						if shape.kind == pointerLoops {
							input += " 9"
						}
						output := ".panic"
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if shape.kind == pointerLoops {
								got, err = core.ExecuteFuel(p, args, 9)
							}
							if err != nil {
								t.Fatalf("%s%s: %v", name, input, err)
							}
							if r.Panic {
								if shape.kind == pointerTotal || got.Status != core.Panicked || errors.Is(got.Cause, core.ErrBounds) != (len(r.Args) == 1 && r.Args[0].Items != nil && len(r.Args[0].Items) == 0) {
									t.Fatalf("%s%s: got %+v, want a panic", name, input, got)
								}
								continue
							}
							if got.Status != core.Returned || len(got.Results) != len(r.Out) {
								t.Fatalf("%s%s: got %+v", name, input, got)
							}
							output = ""
							for i, want := range r.Out {
								result, same := want.lean(got.Results[i], false)
								if !same {
									t.Fatalf("%s%s: got %s, want %+v", name, input, result, want)
								}
								if i != 0 && shape.kind == pointerTotal {
									output += ","
								}
								output += " " + result
							}
							if shape.kind != pointerTotal {
								output = "(.done" + output + ")"
							} else if len(r.Out) > 1 {
								output = " (" + output + ")"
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

func TestPointerValueUses(t *testing.T) {
	const parent = "field parent of type"
	for name, want := range map[string]string{
		"Both":      "unsupported local storage",
		"Depth":     parent,
		"Equal":     "comparison of",
		"First":     "unsupported local storage or address use",
		"Kept":      "Save can change it",
		"Kids":      "field Kids of type",
		"Looped":    "unsupported live value at loop header",
		"Moved":     "where its receiver can be nil",
		"Numbers":   "store to read-only slice",
		"Parent":    parent,
		"Picked":    "unsupported receiver use",
		"Planned":   "unresolved argument",
		"Relabeled": "unsupported local storage or address use",
		"Reversed":  "comparison of two pointers",
		"Save":      "kept = c",
		"Shown":     "unsupported local storage",
		"Stale":     "store to a local variable after its address was used",
		"Whole":     "result of type",
	} {
		if _, err := core.Load(configFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Validate must reject serialized IR that follows a pointer that may be nil,
// that compares pointers or that writes beside them.
func TestPointerValueBoundary(t *testing.T) {
	const key = "record:*example.org/vergo/conformance/m73.Limit"
	const followed = "a pointer is followed where it may be nil"
	record := func(change func(*core.Record)) func(*core.Program) {
		return func(p *core.Program) {
			r := p.Records[key]
			r.Fields = slices.Clone(r.Fields)
			change(&r)
			p.Records[key] = r
		}
	}
	for name, tc := range map[string]struct {
		load, want string
		change     func(*core.Program)
	}{
		"branches swapped": {"Limit.GetMax", followed, func(p *core.Program) {
			p.Entry.Yes, p.Entry.No = p.Entry.No, p.Entry.Yes
		}},
		"test turned round": {"Limit.GetMax", followed, func(p *core.Program) {
			p.Entry.Cond = &core.Expr{Op: "!", Type: "bool", Args: []*core.Expr{p.Entry.Cond}}
		}},
		"no test":       {"Limit.GetMax", followed, func(p *core.Program) { *p.Entry = *p.Entry.Yes }},
		"no panic":      {"Strict", followed, func(p *core.Program) { *p.Entry = *p.Entry.Yes }},
		"other pointer": {"Strict", followed, func(p *core.Program) { p.Entry.Yes.Cond = p.Entry.Cond }},
		"loop without a test": {"Total", followed, func(p *core.Program) {
			p.Entry.Yes, p.Entry.No = p.Entry.No, p.Entry.Yes
		}},
		"loop value": {"Unguarded", followed, func(p *core.Program) {
			var unguard func(*core.Node)
			unguard = func(n *core.Node) {
				for n.Cond != nil && n.Cond.Op == "field" {
					*n = *n.Yes
				}
				if n.Yes != nil {
					unguard(n.Yes)
					unguard(n.No)
				}
			}
			unguard(p.Step)
		}},
		"not marked":   {"Limit.GetMax", "", record(func(r *core.Record) { r.Pointer = false })},
		"extra field":  {"Limit.GetMax", "invalid pointer record", record(func(r *core.Record) { r.Fields = append(r.Fields, core.Field{Name: "Other", Type: "int"}) })},
		"flag renamed": {"Limit.GetMax", "invalid pointer record", record(func(r *core.Record) { r.Fields[0].Name = "Set" })},
		"number":       {"Limit.GetMax", "", record(func(r *core.Record) { r.Fields[1].Type = "int64" })},
		"compared": {"Either", "invalid comparison type", func(p *core.Program) {
			arg := func(i int) *core.Expr { return &core.Expr{Op: "arg", Type: key, ID: i} }
			p.Entry.Cond = &core.Expr{Op: "==", Type: "bool", Args: []*core.Expr{arg(0), arg(1)}}
		}},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, configFixture, ".", tc.load))
			tc.change(p)
			err := core.Validate(p)
			if name == "not marked" {
				// The same IR is a sound model of a function that takes a struct.
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

func TestPointerValueAssumption(t *testing.T) {
	for name, want := range map[string]bool{"Max": true, "Built": true, "Counted": false, "Counter.Add": false} {
		rules := core.ModelAssumptions([]*core.Program{evalLoad(t, configFixture, ".", name)})
		if _, got := rules[core.PointerValuesAssumptionKey]; got != want {
			t.Errorf("%s: %v", name, rules)
		}
	}
}
