package core_test

import (
	"os"
	"path/filepath"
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

// A slice that copies fill has to be filled completely and in order. The package
// fills of internal/hunt/testdata compares the accepted forms with compiled Go.
func TestFilledLists(t *testing.T) {
	bodies := map[string]struct {
		body  string
		ready bool
	}{
		"Text":      {"x := make([]byte, len(a)); copy(x, a)", true},
		"Nested":    {"x := make([]byte, len(a)+len(b)); copy(x[copy(x, a):], b)", true},
		"Lines":     {"x := make([]byte, len(a)+len(b)); copy(x, a); copy(x[len(a):], b)", true},
		"Counted":   {"x := make([]byte, len(a)+len(b)); n := copy(x, a); n += copy(x[n:], b); if n != len(x) { panic(n) }", true},
		"Swapped":   {"x := make([]byte, len(a)+len(b)); copy(x[copy(x, b):], a)", false},
		"Short":     {"x := make([]byte, len(a)+len(b)); copy(x, a)", false},
		"Longer":    {"x := make([]byte, len(a)+1); copy(x, a)", false},
		"Other":     {"x := make([]byte, len(b)); copy(x, a)", false},
		"Between":   {"x := make([]byte, len(a)); a += \"!\"; copy(x, a)", false},
		"Spare":     {"x := make([]byte, len(a), len(a)+len(b)); copy(x, a)", false},
		"Old":       {"x := b; x = make([]byte, len(x)); copy(x, x)", false},
		"Uncounted": {"x := make([]byte, len(a)+len(b)); n := copy(x, a); copy(x[n+1:], b)", false},
	}
	var b strings.Builder
	b.WriteString("package fills\n\n")
	for name, c := range bodies {
		b.WriteString("func Rule" + name + "(a string, b []byte) bool { " + c.body + "; return len(x) >= 0 }\n")
	}
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module example.com/fills\n\ngo 1.24\n", "a.go": "package fills\n", "a_test.go": b.String()} {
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
