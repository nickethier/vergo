package core_test

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const variablesFixture = "../../testdata/conformance/m64_variables"

// Compare compiled functions that read package variables with fresh and
// restored IR and both Lean definitions.
func TestVariables(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []any
		Fuel    int
		Panic   bool
	}
	shapes := map[string]struct {
		count   int
		outcome bool // The model has an outcome for a panic or for a lack of fuel.
	}{
		"Find": {9, false}, "Seats": {9, false}, "Aliases": {9, false},
		"Level.String": {7, false}, "Level.Shift": {35, false},
		"Weekday": {10, true}, "Weekdays": {5, true}, "Fee": {10, true},
		"Settings": {5, false}, "Known": {6, true}, "Capacity": {9, true}, "Unset": {1, false}, "Remote": {7, false},
	}
	// observed turns one observation into an evaluator value and a Lean term.
	var observed func(x any) (core.Value, string)
	observed = func(x any) (core.Value, string) {
		if fields, ok := x.([]any); ok {
			v, terms := core.Value{}, []string{}
			for _, f := range fields {
				value, term := observed(f)
				v.Fields, terms = append(v.Fields, value), append(terms, term)
			}
			return v, "⟨" + strings.Join(terms, ",") + "⟩"
		}
		s := x.(string)
		if text, ok := strings.CutPrefix(s, "x"); ok {
			data, err := hex.DecodeString(text)
			if err != nil {
				t.Fatal(err)
			}
			v, cells := core.Value{Slice: []uint64{}}, []string{}
			for _, b := range data {
				v.Slice, cells = append(v.Slice, uint64(b)), append(cells, fmt.Sprint(b))
			}
			return v, "[" + strings.Join(cells, ",") + "]"
		}
		if s == "true" || s == "false" {
			v := core.Value{}
			if s == "true" {
				v.Word = 1
			}
			return v, s
		}
		n, err := strconv.ParseInt(s, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		return core.Value{Word: uint64(n)}, "(" + s + ")"
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, variablesFixture, "TestNativeVariables")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("variables/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, shape := range shapes {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, variablesFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != shape.count || p.Bits != bits {
						t.Fatalf("%d bits, %d observations", p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						var args, want []core.Value
						var input string
						for _, x := range r.In {
							v, term := observed(x)
							args, input = append(args, v), input+" "+term
						}
						terms := []string{}
						for _, x := range r.Out {
							v, term := observed(x)
							want, terms = append(want, v), append(terms, term)
						}
						status, output := core.Returned, "("+strings.Join(terms, ",")+")"
						if r.Panic {
							status, output = core.Panicked, ".panic"
						} else if shape.outcome {
							output = "(.done " + output + ")"
						}
						for _, p := range []*core.Program{p, q} {
							if r.Fuel > 0 {
								if short, err := core.ExecuteFuel(p, args, r.Fuel-1); err != nil || short.Status != core.Exhausted {
									t.Fatalf("%s: got %+v %v with too little fuel", input, short, err)
								}
							}
							got, err := core.ExecuteFuel(p, args, r.Fuel)
							if err != nil || got.Status != status || !sameValues(got.Results, want) {
								t.Fatalf("%s: got %+v %v, want %+v", input, got, err, r)
							}
						}
						if r.Fuel > 0 {
							oracleExample(&probes, fmt.Sprintf("%s %d", input, r.Fuel-1), ".exhausted")
							input = fmt.Sprintf("%s %d", input, r.Fuel)
						}
						oracleExample(&probes, input, output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func sameValues(a, b []core.Value) bool {
	return slices.EqualFunc(a, b, func(a, b core.Value) bool {
		return a.Word == b.Word && slices.Equal(a.Slice, b.Slice) && sameValues(a.Fields, b.Fields)
	})
}

// A variable that something else can set, or whose declaration Vergo cannot
// read, stays unsupported.
func TestVariableRejections(t *testing.T) {
	const fixed = " is not a known constant: "
	for name, want := range map[string]string{
		"ReadWritten":  "written" + fixed + "Write can change it",
		"ReadDeleted":  "deleted" + fixed + "Delete can change it",
		"ReadCleared":  "cleared" + fixed + "Clear can change it",
		"ReadReplaced": "replaced" + fixed + "Replace can change it",
		"ReadStarted":  "started" + fixed + "an init function can change it",
		"ReadReturned": "returned" + fixed + "Return can change it",
		"ReadSorted":   "sorted" + fixed + "Sort can change it",
		"ReadCopied":   "copied" + fixed + "Copy can change it",
		"ReadAppended": "appended" + fixed + "Append can change it",
		"ReadAliased":  "aliased" + fixed + "Alias can change it",
		"ReadNested":   "nested" + fixed + "Nest can change it",
		"ReadCounted":  "counted" + fixed + "Count can change it",
		"ReadBacking":  "backing" + fixed + "another declaration can change it",
		"ReadShared":   "shared" + fixed + "Share can change it",
		"ReadVersion":  "version" + fixed + "its declaration does not set it",
		"ReadLicense":  "license" + fixed + "its declaration does not set it",
		"ReadComputed": "a package variable holds a value here that Vergo cannot read from its declaration",
		"ReadRatio":    "unsupported SSA instruction",
		"ReadLong":     "at most 128 elements",
		"ReadGrid":     "expected a direct collection access",
		"Every":        "unsupported live value at loop header",
	} {
		if _, err := core.Load(variablesFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// Reports name every variable that a function or its callees read.
func TestVariableAssumptions(t *testing.T) {
	const pkg = "example.org/vergo/conformance/m64"
	for name, want := range map[string][]string{
		"Find":     {pkg + ".plans"},
		"Seats":    {pkg + ".ErrUnknown", pkg + ".plans"},
		"Settings": {pkg + ".fallback", pkg + ".offsets", pkg + ".timeout", pkg + ".verbose"},
		"Capacity": {pkg + ".tiers"},
		"Remote":   {pkg + "/remote.texts"},
	} {
		p := evalLoad(t, variablesFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			if got := p.PackageVariables(); !slices.Equal(got, want) {
				t.Errorf("%s: got %v, want %v", name, got, want)
			}
			text := strings.Join(slices.Collect(maps.Values(core.ModelAssumptions([]*core.Program{p}))), "\n")
			if !strings.Contains(text, "another package or a linker flag") || !strings.Contains(text, want[len(want)-1]) {
				t.Errorf("%s: got %s", name, text)
			}
		}
	}
}

// The validator accepts only constant entries of the right types, and no
// variable without its assumption.
func TestVariableValidation(t *testing.T) {
	text := func() *core.Expr { return &core.Expr{Op: "const", Type: "string"} }
	for name, change := range map[string]func(p *core.Program, e *core.Expr){
		"no entry":       func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:2] },
		"no other":       func(_ *core.Program, e *core.Expr) { e.Args = e.Args[:len(e.Args)-1] },
		"nil entry":      func(_ *core.Program, e *core.Expr) { e.Args[1] = nil },
		"nil key":        func(_ *core.Program, e *core.Expr) { e.Args[0] = nil },
		"computed key":   func(_ *core.Program, e *core.Expr) { e.Args[1] = e.Args[0] },
		"computed value": func(_ *core.Program, e *core.Expr) { e.Args[2] = e.Args[0] },
		"key type":       func(_ *core.Program, e *core.Expr) { e.Args[3] = text() },
		"other type": func(_ *core.Program, e *core.Expr) {
			e.Args[len(e.Args)-1] = &core.Expr{Op: "const", Type: "bool", Value: "true"}
		},
		"result type":    func(_ *core.Program, e *core.Expr) { e.Type = "bool" },
		"list result":    func(_ *core.Program, e *core.Expr) { e.Type = "[]string" },
		"no assumption":  func(p *core.Program, _ *core.Expr) { p.Erased = 0 },
		"unsorted names": func(p *core.Program, _ *core.Expr) { p.Variables = []string{"b", "a"} },
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, variablesFixture, ".", "Level.String")
			e := findLookup(reflect.ValueOf(p))
			if e == nil || core.Validate(p) != nil {
				t.Fatal("no valid lookup")
			}
			change(p, e)
			if core.Validate(p) == nil {
				t.Error("accepted")
			}
		})
	}
}

func findLookup(v reflect.Value) *core.Expr {
	if e, ok := v.Interface().(*core.Expr); ok && e != nil && e.Op == "lookup" {
		return e
	}
	var parts []reflect.Value
	switch v.Kind() {
	case reflect.Pointer:
		if !v.IsNil() {
			parts = append(parts, v.Elem())
		}
	case reflect.Struct:
		for i := range v.NumField() {
			if v.Type().Field(i).IsExported() {
				parts = append(parts, v.Field(i))
			}
		}
	case reflect.Slice:
		for i := range v.Len() {
			parts = append(parts, v.Index(i))
		}
	}
	for _, part := range parts {
		if e := findLookup(part); e != nil {
			return e
		}
	}
	return nil
}
