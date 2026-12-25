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
		"Size.Add": {"s Size", "s.Add(i) > 4"}, "Size.Take": {"s Size", "s.Take(i) != nil"}, "Size.Per": {"s Size", "s.Per(i) > 4"}, "Size.Is": {"s Size", `s.Is("x")`},
		"Size.Sum": {"s Size", "s.Sum(i) > 4"}, "Size.Fill": {"s Size", "s.Fill(i) > 4"}, "Size.Pair": {"s Size", "Pick(s.Pair(i))"}, "List.Any": {"l List", "l.Any(i)"}, "List.Drop": {"l List", "l.Drop(i)"},
		"Size.Next": {"s Size", "s.Next().n > i"}, "Size.Text": {"s Size", `s.Text(i) == "x"`}, "Size.In": {"s Size, w []int", "s.In(w)"}, "Grid.Set": {"g Grid", "g.Set(i)"}, "Size.Than": {"s Size", "s.Than(Size{i})"}, "Size.Self": {"s Size", "s.Self(i).n > 4"},
		"Size.Row": {"s Size, w [4]int", "s.Row(w)"}, "Size.Rows": {"s Size", "s.Rows()[1] > 4"}, "Memo.Hit": {"m Memo", "m.Hit(i)"}, "Memo.Get": {"m Memo", "m.Get(i) > 3"}, "Size.Same": {"s Size", "s.Same(&s)"},
		"Make": {"k int", "Make(i).n == 3"}, "SumTo": {"s []int", "SumTo(s, i) == 3"},
	}
	for name, c := range calls {
		fmt.Fprintf(&rules, "func Rule%s(%s, n int) bool {\n\tfor i := 0; i < n; i++ {\n\t\tif %s {\n\t\t\treturn n > 0\n\t\t}\n\t}\n\treturn true\n}\n", strings.ReplaceAll(name, ".", ""), c[0], c[1])
	}
	root := suggestModule(t, map[string]string{"code_test.go": rules.String(), "code.go": `package shop

import "errors"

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
func (s *Size) Add(i int) int    { s.n += i; return s.n }
func (s *Size) Take(i int) error { if s.n < i { return errors.New("x") }; s.n -= i; return nil }
func (s *Size) Per(i int) int    { return s.n / i }
func (s *Size) Is(t string) bool { return len(t) == s.n }
func (s *Size) Sum(i int) int    { t := 0; for j := 0; j < i; j++ { t += s.n }; return t }
func (s *Size) Fill(i int) int   { for j := 0; j < i; j++ { s.n += j }; return s.n }
func (s *Size) Pair(i int) (int, bool) { return s.n, i > 2 }
func (l *List) Any(i int) bool   { return len(l.words) > i }
func (l *List) Drop(i int) bool  { l.words = nil; return i > 2 }
func (s *Size) Next() Size       { return Size{s.n+1} }
func (s *Size) Text(i int) string { if i > s.n { return "x" }; return "" }
func (s *Size) In(w []int) bool  { return len(w) > s.n }
func (g *Grid) Set(i int) bool   { g.cells[0] = i; return i > 2 }
func (s *Size) Than(o Size) bool { return s.n > o.n }
func (s *Size) Self(i int) *Size { s.n = i; return s }
func (s *Size) Row(w [4]int) bool { return w[1] > s.n }
func (s *Size) Rows() [4]int { return [4]int{s.n} }
type Memo struct { n int; f func() }
func (m *Memo) Hit(i int) bool { m.n = i; return i > 2 }
func (m *Memo) Get(i int) int { return m.n + i }
func (s *Size) Same(o *Size) bool { return o != nil && s.n == o.n }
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
