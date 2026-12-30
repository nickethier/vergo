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
