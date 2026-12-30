package core_test

import (
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// A copy of a slice or a map can go to a variable that becomes a field of a
// struct, see shared_state.go. The model once left that field empty. The package
// clones of internal/hunt/testdata has more of them.
func TestClonesInFields(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.com/clones\n\ngo 1.24\n",
		"a.go": `package clones

import "maps"

func each(n int, f func(int)) {
	for i := range n {
		f(i)
	}
}

func List(a []int, n int) int {
	x := make([]int, len(a))
	copy(x, a)
	each(n, func(i int) { x = append(x, i) })
	return len(x)
}

func Loop(a []int) (int, int) {
	x := make([]int, len(a))
	copy(x, a)
	for i := range x {
		x = append(x, i)
		x[0]++
	}
	return len(x), x[0]
}

func Map(a, n int) (int, int) {
	m := map[int]int{a: 7}
	x := maps.Clone(m)
	each(n, func(i int) {
		if i == 3 {
			x = nil
		}
	})
	return len(x), x[a]
}
`} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	list := core.Value{Slice: []uint64{5, 6}}
	checkEval(t, evalLoad(t, dir, ".", "List"), []core.Value{list, {Word: 3}}, nil, 5)
	checkEval(t, evalLoad(t, dir, ".", "Loop"), []core.Value{list}, nil, 4, 7)
	clone := evalLoad(t, dir, ".", "Map")
	checkEval(t, clone, []core.Value{{Word: 1}, {Word: 2}}, nil, 1, 7)
	checkEval(t, clone, []core.Value{{Word: 1}, {Word: 4}}, nil, 0, 0)
}

// A direct copy can use concatenation only when the copies fill the slice
// completely and in order. A rule can also unfold the writes. Check the
// actual bytes, including partial copies and the zeroes left by make.
func TestFilledLists(t *testing.T) {
	bodies := map[string]struct {
		body string
		want string
	}{
		"Text":      {"x := make([]byte, len(a)); copy(x, a)", "ab"},
		"Nested":    {"x := make([]byte, len(a)+len(b)); copy(x[copy(x, a):], b)", "abcd"},
		"Lines":     {"x := make([]byte, len(a)+len(b)); copy(x, a); copy(x[len(a):], b)", "abcd"},
		"Counted":   {"x := make([]byte, len(a)+len(b)); n := copy(x, a); n += copy(x[n:], b); if n != len(x) { panic(n) }", "abcd"},
		"Swapped":   {"x := make([]byte, len(a)+len(b)); copy(x[copy(x, b):], a)", "cdab"},
		"Short":     {"x := make([]byte, len(a)+len(b)); copy(x, a)", "ab\x00\x00"},
		"Longer":    {"x := make([]byte, len(a)+1); copy(x, a)", "ab\x00"},
		"Other":     {"x := make([]byte, len(b)); copy(x, a)", "ab"},
		"Between":   {"x := make([]byte, len(a)); a += \"!\"; copy(x, a)", "ab"},
		"Spare":     {"x := make([]byte, len(a), len(a)+len(b)); copy(x, a)", "ab"},
		"Old":       {"x := b; x = make([]byte, len(x)); copy(x, x)", "\x00\x00"},
		"Uncounted": {"x := make([]byte, len(a)+len(b)); n := copy(x, a); copy(x[n+1:], b)", "ab\x00c"},
	}
	var b strings.Builder
	b.WriteString("package fills\n\n")
	for name, c := range bodies {
		b.WriteString("func Rule" + name + "(a string, b []byte) bool { " + c.body + "; return string(x) == " + strconv.Quote(c.want) + " }\n")
	}
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module example.com/fills\n\ngo 1.24\n", "a.go": "package fills\n", "a_test.go": b.String()} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	report, _, err := core.LoadRules(dir, nil)
	if err != nil || len(report.Rules) != len(bodies) {
		t.Fatalf("%d rules, %v, %v", len(report.Rules), err, report.Errors)
	}
	for _, r := range report.Rules {
		if r.Program == nil {
			t.Errorf("%s: %v", r.Name, r.Issue)
			continue
		}
		checkEval(t, r.Program, []core.Value{{Slice: []uint64{'a', 'b'}}, {Slice: []uint64{'c', 'd'}}}, nil, 1)
	}
}

// Loops over maps that the code builds have to give the same result in every
// order. The package extremes of internal/hunt/testdata compares the accepted
// ones with compiled Go.
func TestExtremesOfMaps(t *testing.T) {
	const code = `package extremes

type head struct{ rev int }
type reply struct {
	head *head
	n    int
}
type replies map[string]*reply
`
	bodies := map[string]struct {
		body  string
		ready bool
	}{
		"Less":     {"for _, r := range s { if r.n < x { x = r.n } }", true},
		"Deep":     {"for _, r := range s { if v := r.head.rev; x > v { x = v } }", true},
		"Greatest": {"for _, r := range s { if x <= r.n { x = r.n } }", true},
		"Min":      {"for _, r := range s { x = min(x, r.n) }", true},
		"Continue": {"for _, r := range s { if r == nil { continue }; x = max(r.n, x) }", true},
		"Pair":     {"y := 9; for _, r := range s { if r.n < x { x = r.n }; y = max(y, r.n) }; x += y", true},
		"Other":    {"for _, r := range s { if r.n < x { x = r.n + 1 } }", false},
		"Crossed":  {"for _, r := range s { if r.n < x { x = r.n }; if r.n > x { x = r.n } }", false},
		"Read":     {"y := 0; for _, r := range s { if r.n < x { x = r.n }; y += x }; x = y", false},
		"Own":      {"for _, r := range s { x = min(x, x+r.n) }", false},
		"Else":     {"for _, r := range s { if r.n < x { x = r.n } else { x = 3 } }", false},
		"Break":    {"for _, r := range s { if r.n > 2 { x = min(x, r.n); break } }", false},
		"Leaves":   {"for _, r := range s { if r.n > 2 { return true } }", false},
		"Defers":   {"defer func() { recover() }(); for _, r := range s { x = min(x, r.n) }", false},
	}
	var b strings.Builder
	b.WriteString("package extremes\n\n")
	for name, c := range bodies {
		b.WriteString("func Rule" + name + "(ns map[string]int, x int) bool { s := make(replies); for k, n := range ns { s[k] = &reply{head: &head{n}, n: n} }; " + c.body + "; return x >= 0 }\n")
	}
	b.WriteString("func RuleTwice(ns map[string]int) bool { return least(ns) == least(ns) }\n")
	b.WriteString("func least(ns map[string]int) int { x := 0; for _, n := range ns { x = min(x, n) }; return x }\n")
	b.WriteString("func RuleTwiceLast(ns map[string]int) bool { return last(ns) == last(ns) }\n")
	b.WriteString("func last(ns map[string]int) int { x := 0; for _, n := range ns { x = n }; return x }\n")
	b.WriteString("func RuleStored(ns map[string]int, k string) bool { s, r := make(replies), &reply{}; for k, n := range ns { r.n += n; s[k] = r }; return s[k] == nil || s[k].n == r.n }\n")
	bodies["Twice"], bodies["TwiceLast"], bodies["Stored"] = bodies["Min"], bodies["Own"], bodies["Own"]
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module example.com/extremes\n\ngo 1.24\n", "a.go": code, "a_test.go": b.String()} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := core.Rules(dir, nil)
	if err != nil || len(report.Rules) != len(bodies) {
		t.Fatalf("%d rules, %v, %v", len(report.Rules), err, report.Errors)
	}
	for _, r := range report.Rules {
		if ready := r.Status == core.RuleReady; ready != bodies[strings.TrimPrefix(r.Name, "Rule")].ready {
			t.Errorf("%s: ready %v, issue %+v", r.Name, ready, r.Issue)
		}
	}
}
