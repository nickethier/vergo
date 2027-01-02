package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/catalog"
)

// Compare compiled Go, the evaluator and both Lean definitions for functions
// that read tables with slices.
func TestTablesOfSlices(t *testing.T) {
	compareCatalog(t, map[string]any{
		"Can": catalog.Can, "Granted": catalog.Granted, "After": catalog.After, "At": catalog.At, "Row": catalog.Row, "Moves": catalog.Moves,
		"Feature": catalog.Feature, "Cost": catalog.Cost, "Reversed": catalog.Reversed, "Granting": catalog.Granting, "Extended": catalog.Extended,
		"Moved": catalog.Moved,
	})
}

// The same for functions that copy maps and sort their keys.
func TestMapHelpers(t *testing.T) {
	compareCatalog(t, map[string]any{
		"Keys": catalog.Keys, "Values": catalog.Values, "Collected": catalog.Collected, "ByHand": catalog.ByHand, "ValuesByHand": catalog.ValuesByHand,
		"OwnKeys": catalog.OwnKeys, "OwnValues": catalog.OwnValues, "InOrder": catalog.InOrder, "Total": catalog.Total, "Weights": catalog.Weights,
		"Lengths": catalog.Lengths, "TableKeys": catalog.TableKeys, "Merge": catalog.Merge, "Copies": catalog.Copies, "Same": catalog.Same,
		"Without": catalog.Without, "Words": catalog.Words, "Before": catalog.Before, "Twice": catalog.Twice, "EachCopy": catalog.EachCopy,
		"Long": catalog.Long, "StateKeys": catalog.StateKeys, "Page": catalog.Page[int],
	})
}

func compareCatalog(t *testing.T, functions map[string]any) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/catalog", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[catalog.Role]():
			return []catalog.Role{"", "a", "b", "c"}
		case reflect.TypeFor[catalog.State]():
			return []catalog.State{-1, 0, 1, 2, 3}
		case reflect.TypeFor[catalog.Step]():
			return []catalog.Step{{From: 0, To: 1}, {From: 2}, {From: 1, To: 2}, {From: 3, To: 3}}
		case reflect.TypeFor[string]():
			return []string{"", "a", "b", "r", "x"}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"b", "", "a", "b"}, {"c", "cc", "a"}}
		case reflect.TypeFor[[]catalog.Role]():
			return [][]catalog.Role{nil, {"a", "c", "b", "a"}}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {4, 5, 6}}
		case reflect.TypeFor[map[string]int]():
			return []map[string]int{nil, {"a": 5}, {"c": 7, "": 2, "a": -1, "b": 2}}
		case reflect.TypeFor[map[catalog.State]string]():
			return []map[catalog.State]string{nil, {2: "a", 0: "b", -1: ""}}
		}
		return []int{-1, 0, 1, 2}
	})
}

// Validate checks the types of a copied map and of the lists from a map.
func TestMapHelperValidation(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, c := range []struct{ function, op string }{{"Copies", "map-union"}, {"Keys", "map-keys"}, {"Values", "map-values"}} {
		for name, change := range map[string]func(e *core.Expr){
			"no map":      func(e *core.Expr) { e.Args = nil },
			"nil map":     func(e *core.Expr) { e.Args[0] = nil },
			"another map": func(e *core.Expr) { e.Args = append(e.Args, e.Args[0], e.Args[0]) },
			"map type":    func(e *core.Expr) { e.Args[0] = &core.Expr{Op: "const", Type: "map[uint8]bool", Value: "[]"} },
			"not a map":   func(e *core.Expr) { e.Args[0] = &core.Expr{Op: "const", Type: "int", Value: "0"} },
			"type":        func(e *core.Expr) { e.Type = "[]uint8" },
			"bad type":    func(e *core.Expr) { e.Type = "map[[2]uint8]int" },
		} {
			t.Run(c.function+"/"+name, func(t *testing.T) {
				p := evalLoad(t, "./testdata/catalog", ".", c.function)
				e := findOp(reflect.ValueOf(p), c.op)
				if e == nil || core.Validate(p) != nil {
					t.Fatal("no valid operation")
				}
				if change(e); core.Validate(p) == nil {
					t.Error("accepted")
				}
			})
		}
	}
}

// Only code that calls maps.Clone needs the assumption about it.
func TestMapCloneAssumption(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]bool{"Same": true, "Merge": true, "Without": true, "Before": true, "Copies": false, "Keys": false} {
		p := evalLoad(t, "./testdata/catalog", ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			got := false
			for _, text := range core.ModelAssumptions([]*core.Program{p}) {
				got = got || strings.Contains(text, "maps.Clone")
			}
			if got != want {
				t.Errorf("%s: got %v", name, got)
			}
		}
	}
}

// See the comments in rejected.go for what goes wrong in each function.
func TestTableAndMapBoundary(t *testing.T) {
	const suite = "../../testdata/conformance/m107_tables"
	const isNil, order, twice = "write to the result of maps.Clone, which is nil if its argument is", "range over a map that is not a parameter", "range over more than once"
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"NilClone": isNil, "NilCopy": isNil, "NilLater": isNil, "CopyArgument": "maps.Copy to a map that the function did not make",
		"OwnOrder": order, "OwnTies": order, "Sum": order, "TwoOrders": twice, "Positive": "maps.DeleteFunc",
		"ReadReturned": "Return can change it", "ReadStored": "Store can change it", "ReadAppended": "Append can change it", "ReadPassed": "Pass can change it",
		"ReadCopied": "Copy can change it", "ReadGeneric": "Generic can change it", "ReadInner": "Inner can change it",
	} {
		if _, err := core.Load(suite, ".", name); err == nil || !strings.Contains(err.Error(), want) || strings.Contains(err.Error(), "vergo sort") {
			t.Errorf("%s: got %v", name, err)
		}
	}
}

// The model of a map in a field says whether it is nil. A clone can be.
func TestClonedMapInField(t *testing.T) {
	t.Setenv("GOWORK", "off")
	if !catalog.HeldClone(nil) || catalog.HeldCopy(nil) {
		t.Fatal("Go changed")
	}
	if _, err := core.Load("./testdata/catalog", ".", "HeldClone"); err == nil || !strings.Contains(err.Error(), "needs a new map or nil") {
		t.Errorf("clone: %v", err)
	}
	if _, err := core.Load("./testdata/catalog", ".", "HeldCopy"); err != nil {
		t.Errorf("copy: %v", err)
	}
}

// A MapUpdate in the generic body has an interface constraint until
// instantiation. Neither the inner nor the held map pass can use it yet.
func TestGenericMapWrite(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := writeFixture(t, map[string]string{
		"go.mod": "module example.org/store\n\ngo 1.26\n",
		"store.go": `package store
import "maps"
type table map[string]int
type Store struct{ M table }
func set[M ~map[string]int](m M, k string, v int) { m[k+"!"] = v }
func Update(s Store, key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M { set(s.M, k, v+1) }
	return s.M[key]
}
`,
	})
	if _, err := core.Load(dir, ".", "Update"); err == nil || strings.Contains(err.Error(), "crashed") {
		t.Fatalf("expected a clean refusal of a write to another key, got %v", err)
	}
}
