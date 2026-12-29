package core

import (
	"fmt"
	"strings"
	"testing"
)

// The model of many branches in a row grows with their number, and not with the
// number of ways through them.
func TestLongBranches(t *testing.T) {
	const short, long = 12, 24
	shapes := map[string]string{
		"line": "func line%d(x uint32, y int) (int, []int) {\n\tn := 0\n\tvar out []int\n%s\treturn n, out\n}\n",
		"loop": "func loop%d(xs []uint32, y int) (int, []int) {\n\tn := 0\n\tvar out []int\n\tfor _, x := range xs {\n%s\t}\n\treturn n, out\n}\n",
	}
	src := "package p\n"
	for _, shape := range shapes {
		for _, n := range []int{3, short, long} {
			var body strings.Builder
			for k := range n {
				fmt.Fprintf(&body, "\t\tif x>>%d&1 != 0 {\n\t\t\tn += y\n\t\t\tout = append(out, n+%d)\n\t\t}\n", k, k)
			}
			src += fmt.Sprintf(shape, n, body.String())
		}
	}
	dir := writeModule(t, map[string]string{"p.go": src})
	for shape := range shapes {
		size := map[int]int{}
		for _, n := range []int{3, short, long} {
			p, err := Load(dir, ".", fmt.Sprint(shape, n))
			if err != nil {
				t.Fatal(err)
			}
			if p.SmallSteps != (n > 3) {
				t.Errorf("%s%d: small steps: %v", shape, n, p.SmallSteps)
			}
			model, err := Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			size[n] = len(model)
		}
		if size[long] > 3*size[short] {
			t.Errorf("%s: the model has %d bytes for %d branches and %d for %d", shape, size[short], short, size[long], long)
		}
	}
}

// Code that shares memory with something else stays where it is.
func TestLongBranchRejections(t *testing.T) {
	for _, name := range []string{"SharedInput", "SharedRoom", "Filter", "FilterTwice", "Stores", "StoresAlias", "Maps", "Deferred"} {
		if _, err := Load("../hunt/testdata/branches", ".", name); err == nil {
			t.Errorf("%s has a model", name)
		}
	}
}
