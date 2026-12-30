package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const unknownErrorRules = `package shop

import "errors"

type Weight float64
type Many []string
type Point struct{ X int }
type Pointed struct{ X int }

func (Weight) Error() string   { return "weight" }
func (Many) Error() string     { return "many" }
func (*Pointed) Error() string { return "pointed" }

func Pass(id string, err error) error {
	if id == "" {
		return nil
	}
	return err
}
func Fresh() error { return errors.New("x") }

// Both errors can hold a slice, and then Go panics. Weight can be a NaN.
func RuleInput(id string, err error) bool { return id == "" || Pass(id, err) == err }
func RuleInputs(a, b error) bool          { return a != b }
func RuleGuarded(id string, err error) bool {
	return id == "" || err == nil || err == errors.ErrUnsupported || Pass(id, err) == err
}
func RuleMany(x string) bool    { a := error(Many{x}); b := Pass(x, a); return a == b }

// Vergo can follow these to a comparison of two known values.
func RuleWeight(x float64) bool { a, b := error(Weight(x)), error(Weight(x)); return a == b }
func RulePointers(x int) bool   { a := error(&Pointed{x}); b := Pass("a", a); return a == b }

// The model gives an error a Kind of its own only if the call runs once.
func RuleLoop(n int) bool {
	var last error
	same := false
	for range n {
		err := errors.New("x")
		same = same || last == err
		last = err
	}
	return !same
}
func Again(n int, old error) bool {
	err := errors.New("x")
	if n <= 0 {
		return err != old
	}
	return Again(n-1, err)
}
func RuleHelper(n int, old error) bool { return Again(n, old) }
func RuleRecursive(n int, old error) bool {
	err := errors.New("x")
	if n <= 0 || n > 3 {
		return err != old
	}
	return RuleRecursive(n-1, err)
}

func RuleCalls(x int) bool      { return Fresh() != Fresh() }
func RuleKnown(id string) bool { err := errors.New("x"); return id == "" || Pass(id, err) == err }
`

func TestUnknownErrorEquality(t *testing.T) {
	dir := writeFixture(t, map[string]string{"go.mod": "module example.com/shop\n\ngo 1.26\n", "shop.go": "package shop\n", "shop_test.go": unknownErrorRules})
	found, _, err := core.LoadRules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	if len(found.Rules) != strings.Count(unknownErrorRules, "\nfunc Rule") {
		t.Fatalf("%d rules", len(found.Rules))
	}
	for _, r := range found.Rules {
		if accepted := r.Program != nil; accepted != strings.Contains("RuleKnown RuleWeight RulePointers RuleCalls", r.Name) {
			t.Errorf("%s: accepted is %v", r.Name, accepted)
		}
	}
}

// A caller can pass the same error twice, or two errors that print alike.
// The identity of nil is irrelevant. The model must cover all three cases.
func TestOutsideErrorIdentity(t *testing.T) {
	dir := writeFixture(t, map[string]string{
		"go.mod": "module example.com/store\n\ngo 1.26\n", "store.go": "package store\n",
		"store_test.go": `package store
import "errors"
func pass(id string, e error)error{if id=="" {return nil};return e}
func RuleInput(id string,e error)bool{return id==""||pass(id,e)==e}
func RuleInputs(a,b error)bool{return a==b}
func RuleGuarded(id string,e error)bool{return id==""||e==nil||e==errors.ErrUnsupported||pass(id,e)==e}
func RuleNil(e error)bool{return pass("",e)==nil}
func RuleSentinel(e error)bool{return e!=errors.ErrUnsupported||pass("a",e)==errors.ErrUnsupported}
func RuleLoop(n int, e error)bool{for range n{if e==errors.New("a"){return false}};return true}
`})
	found, _, err := core.LoadRules(dir, nil)
	if err != nil || len(found.Rules) != 6 {
		t.Fatalf("load: %v, %d rules", err, len(found.Rules))
	}
	for _, r := range found.Rules {
		p := r.Program
		if r.Name == "RuleLoop" {
			if p != nil {
				t.Error("accepted a fresh error in a loop")
			}
			continue
		}
		if p == nil {
			t.Errorf("%s blocked: %v", r.Name, r.Issue)
			continue
		}
		want := r.Name != "RuleNil" && r.Name != "RuleSentinel"
		assumptions := core.ModelAssumptions([]*core.Program{p})
		if (assumptions[core.ComparableErrorsKey] == core.ComparableErrorsAssumption) != want {
			t.Errorf("%s assumptions %v", r.Name, assumptions)
		}
		if r.Name != "RuleInputs" {
			continue
		}
		replay, _ := replayModel(t, p)
		for _, m := range []*core.Program{p, replay} {
			record := m.Records["record:error"]
			if record.Identity == 0 {
				t.Fatal("no identity")
			}
			value := func(kind, id uint64) core.Value {
				v := core.Value{Fields: make([]core.Value, len(record.Fields))}
				v.Fields[0].Word = kind
				v.Fields[record.Identity].Word = id
				return v
			}
			a, b, c, d := value(0, 1), value(0, 2), value(255, 1), value(255, 2)
			for _, test := range []struct {
				x, y core.Value
				want uint64
			}{{a, b, 1}, {a, c, 0}, {d, b, 0}, {c, c, 1}, {c, d, 0}} {
				checkEval(t, m, []core.Value{test.x, test.y}, nil, test.want)
			}
		}
	}
}

func TestNonComparableErrorsInModule(t *testing.T) {
	for _, typ := range []string{"[]int", "map[int]int", "func()", "float64", "struct{ Data any }", "[2]float32"} {
		dir := writeFixture(t, map[string]string{"go.mod": "module example.com/store\n\ngo 1.26\n", "store.go": "package store\n", "local/local.go": "package local\ntype Trouble " + typ + "\nfunc(Trouble)Error()string{return \"bad\"}\n", "store_test.go": "package store\nfunc RulePair(a,b error)bool{return a==b}\n"})
		found, _, err := core.LoadRules(dir, nil)
		if err != nil || len(found.Rules) != 1 || found.Rules[0].Program != nil {
			t.Errorf("expected rejection for %s, got %v %v", typ, found.Rules, err)
		}
	}
}
