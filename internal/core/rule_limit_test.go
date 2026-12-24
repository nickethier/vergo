package core

import (
	"fmt"
	"strings"
	"testing"
)

// Scan's note about loops must agree with what rules can really do. If this
// fails because rules can do more now, change ruleLimit.
func TestRuleLimits(t *testing.T) {
	var rules strings.Builder
	rules.WriteString("package shop\n")
	calls := map[string][2]string{ // function: inputs of the rule, call
		"List.Has": {"l List", "l.Has(i)"}, "Size.Has": {"s Size", "s.Has(i)"}, "Level.Above": {"l Level", "l.Above(i)"},
		"Within": {"s Size", "Within(s, i)"}, "Small": {"k int", "Small(i)"}, "Divide": {"k int", "Divide(i, k) == 7"},
		"Longer": {"s string", "Longer(s, i)"}, "Fewer": {"s []int", "Fewer(s, i)"}, "At": {"s []int", "At(s, i)"},
		"Check": {"k int", "Check(i) != nil"}, "All": {"s []int", "All(s)"}, "Steps": {"k int", "Steps(i)"},
		"Grid.Has": {"g Grid", "g.Has(i)"}, "Size.Over": {"s Size", "s.Over(i)"}, "Two": {"k int", "Pick(Two(i))"}, "Pick": {"k int", "Pick(i, true)"},
		"First": {"s [4]int", "First(s, i)"}, "ByteAt": {"s string", "ByteAt(s, i)"}, "Name": {"k int", `Name(i) == "x"`}, "Names": {"s []string", "Names(s, i)"},
		"Make": {"k int", "Make(i).n == 3"}, "SumTo": {"s []int", "SumTo(s, i) == 3"},
	}
	for name, c := range calls {
		fmt.Fprintf(&rules, "func Rule%s(%s, n int) bool {\n\tfor i := 0; i < n; i++ {\n\t\tif %s {\n\t\t\treturn n > 0\n\t\t}\n\t}\n\treturn true\n}\n", strings.ReplaceAll(name, ".", ""), c[0], c[1])
	}
	root := suggestModule(t, map[string]string{"code_test.go": rules.String(), "code.go": `package shop

type List struct{ words []uint64 }
type Size struct{ n int }
type Level int
type Grid struct{ cells [4]int }

func (l List) Has(i int) bool    { return i >= 0 && i < len(l.words) && l.words[i] != 0 }
func (s Size) Has(i int) bool    { return i > s.n }
func (l Level) Above(i int) bool { return int(l) > i }
func Within(s Size, i int) bool  { return i > s.n }
func (g Grid) Has(i int) bool    { return i > g.cells[0] }
func (s *Size) Over(i int) bool  { return i > s.n }
func Two(i int) (int, bool)      { return i, i > 2 }
func Pick(i int, ok bool) bool   { return ok && i > 2 }
func First(a [4]int, i int) bool { return a[1] > i }
func ByteAt(s string, i int) bool { return s[i] == 'x' }
func Names(s []string, i int) bool { return len(s) > i }
func Make(i int) Size            { return Size{i} }
func Name(i int) string {
	if i > 2 {
		return "x"
	}
	return ""
}
func SumTo(s []int, k int) int {
	t := 0
	for i := 0; i < k; i++ {
		t += s[i]
	}
	return t
}
func Small(i int) bool           { return i < 3 }
func Divide(i, j int) int        { return i / j }
func Longer(s string, i int) bool { return len(s) > i }
func Fewer(s []int, i int) bool  { return len(s) < i }
func At(s []int, i int) bool     { return s[i] > 2 }
func Check(i int) error          { return nil }
func All(s []int) bool {
	for _, x := range s {
		if x > 3 {
			return false
		}
	}
	return true
}
func Steps(n int) bool {
	for i := 0; i < n; i++ {
		if i > 100 {
			return false
		}
	}
	return true
}
`})
	report, err := Rules(root, nil)
	if err != nil {
		t.Fatal(err, report.Errors)
	}
	ready := map[string]bool{}
	for _, r := range report.Rules {
		ready[r.Name] = r.Status == RuleReady
	}
	found, err := Discover(root)
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range found.Packages[0].Symbols {
		if s.Status != discoveryCandidate {
			t.Errorf("%s: %+v", s.Selector, s.Blocker)
		}
		if ok := ready["Rule"+strings.ReplaceAll(s.Selector, ".", "")]; ok != (s.RuleLimit == "") {
			t.Errorf("a rule with a loop can call %s: %v, but scan says %q", s.Selector, ok, s.RuleLimit)
		}
	}
	if len(report.Rules) != len(calls) || len(found.Packages[0].Symbols) != len(calls) {
		t.Errorf("%d rules, %d functions", len(report.Rules), len(found.Packages[0].Symbols))
	}
}
