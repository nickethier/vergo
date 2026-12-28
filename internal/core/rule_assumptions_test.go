package core

import (
	"slices"
	"strings"
	"testing"
)

// People get one line about all structs with skipped fields, after the others.
func TestRuleAssumptionLines(t *testing.T) {
	skipped := func(name string) string {
		_, text := skippedAssumption("record:"+name, []SkippedField{{Name: "mu", Type: "sync.Mutex"}})
		return text
	}
	const trusted = "Go rounds."
	pay, state := skipped("example.org/pay.Order"), skipped("example.org/lib/internal/impl.State")
	var a RuleAssumptions
	a.Add("example.org/pay.RuleA", []string{pay}, nil)
	if got := a.Lines(); !slices.Equal(got, []string{pay}) {
		t.Errorf("one struct: %q", got)
	}
	a.Add("example.org/pay.RuleB", []string{pay, state, trusted}, nil)
	if got := a.Full(); !slices.Equal(got, []string{pay, state, trusted}) {
		t.Errorf("full: %q", got)
	}
	got := a.Lines()
	if len(got) != 2 || got[0] != trusted || !strings.Contains(got[1], "these structs: impl.State, pay.Order. ") || !strings.Contains(got[1], "-assumptions") {
		t.Errorf("folded: %q", got)
	}
	names := shortNames([]string{"b.org/x.T", "a.org/x.T", "a.org/y.U[b.org/x.T]", "struct{A a.org/x.T}"})
	if !slices.Equal(names, []string{"a.org/x.T", "a.org/y.U[b.org/x.T]", "b.org/x.T", "an unnamed struct"}) {
		t.Errorf("names: %q", names)
	}
}
