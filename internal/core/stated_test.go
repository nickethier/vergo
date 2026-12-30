package core

import (
	"strings"
	"testing"
)

// Lean gives a call one argument at a time, and cannot find the type of a list
// that comes from three or more arguments, so the model has to say it.
func TestStatedLists(t *testing.T) {
	dir := writeModule(t, map[string]string{"p.go": `package p

func three(a, b, c int) []int {
	if a > b {
		return []int{b, a, c}
	}
	return []int{a, b, c}
}

func two(a, b int) []int {
	if a > b {
		return []int{b, a}
	}
	return []int{a, b}
}

func At(a, b, c, i int) int { return three(a, b, c)[i] }

func Few(a, b, i int) int { return two(a, b)[i] }
`})
	for name, want := range map[string]bool{"At": true, "Few": false} {
		p, err := Load(dir, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		model, err := Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		if got := strings.Contains(model, " : List (Int)).length"); got != want {
			t.Errorf("%s: the model states the type of the list: %v\n%s", name, got, model)
		}
	}
}
