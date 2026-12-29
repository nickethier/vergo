package core_test

import (
	"os"
	"path/filepath"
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
