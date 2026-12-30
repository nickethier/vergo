package main

import (
	"os"
	"strings"
	"testing"
)

// A rule named RuleFalse is false for at least one input.
const moreVisitorRules = `
func RuleFalseVisitorTokenKept(language, token string, found bool) bool {
	vs, ctx := visit(language, found, token)
	return vs.Token(ctx) == token
}

func RuleFalseVisitorForgetsAll(language, name, value string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Put(ctx, name, value)
	vs.Forget(ctx, name)
	return vs.Text(ctx, "language") == ""
}

func RuleFalseVisitorsApart(language, name, value string) bool {
	vs, a := visit(language, true, "a")
	b, _ := vs.Load(a, "b")
	vs.Put(a, name, value)
	return vs.Text(b, name) != value
}

func RuleFalseVisitorNeverPanics(language, name string, loaded bool) bool {
	vs, ctx := visit(language, true, "t")
	if !loaded {
		ctx = context.Background()
	}
	return vs.Text(ctx, name) == "" || name == "language"
}

func RuleFalseVisitorUnchanged(language, name string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Forget(ctx, name)
	return !vs.Changed(ctx)
}

type denied struct{}

func (*denied) Error() string { return "denied" }

type outcome struct{ err error }
type outcomeKey struct{}

func reach(err error) *outcome {
	return context.WithValue(context.Background(), outcomeKey{}, &outcome{err}).Value(outcomeKey{}).(*outcome)
}
func asError(d *denied) error { return d }

// An interface that holds a nil pointer is not nil.
func RuleTypedNil(n int) bool      { var d *denied; return reach(asError(nil)).err == d }
func RuleNilError(n int) bool      { var d *denied; return reach(nil).err != d }
func RuleFalseTypedNil(n int) bool { var d *denied; return reach(asError(nil)).err != d }
func RuleFalseNilError(n int) bool { var d *denied; return reach(nil).err == d }
`

func TestVisitorRules(t *testing.T) {
	source, err := os.ReadFile("../../testdata/rules/shop/visitors.go")
	if err != nil {
		t.Fatal(err)
	}
	tests, err := os.ReadFile("../../testdata/rules/shop/visitors_test.go")
	if err != nil {
		t.Fatal(err)
	}
	proveRules(t, string(source), strings.Replace(string(tests), "func RuleVisitorKeepsLanguage", "func RuleFalseVisitorKeepsLanguage", 1)+moreVisitorRules, 16)
}
