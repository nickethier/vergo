package main

import (
	"os"
	"strings"
	"testing"
)

// These rules are false for at least one input.
const falseVisitorRules = `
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
	proveRules(t, string(source), strings.Replace(string(tests), "func RuleVisitorKeepsLanguage", "func RuleFalseVisitorKeepsLanguage", 1)+falseVisitorRules, 12)
}
