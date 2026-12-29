package core_test

import (
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/inserts"
)

// The new bodies give the same results as Go.
func TestInsertAndCompact(t *testing.T) {
	t.Setenv("GOWORK", "off")
	compareFunctions(t, "./testdata/inserts", map[string]any{
		"In": inserts.In, "InNew": inserts.InNew, "InMany": inserts.InMany, "InNone": inserts.InNone, "InText": inserts.InText,
		"InField": inserts.InField, "Loop": inserts.Loop, "Both": inserts.Both, "Comp": inserts.Comp, "CompIn": inserts.CompIn,
		"CompSort": inserts.CompSort, "CompFn": inserts.CompFn, "CompOrder": inserts.CompOrder, "CompText": inserts.CompText,
		"CompRec": inserts.CompRec, "FnValue": inserts.FnValue, "CompDropLen": inserts.CompDropLen, "CompFloat": inserts.CompFloat,
	}, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[string]():
			return []string{"", "a"}
		case reflect.TypeFor[[]string]():
			return [][]string{nil, {"a"}, {"a", "a", "", "b", "b", "a"}}
		case reflect.TypeFor[[]int]():
			return [][]int{nil, {1}, {2, 2}, {3, 1, 2}, {1, 1, 2, 3, 3, 3, 1}}
		case reflect.TypeFor[int8]():
			return []int8{0, 5}
		}
		return []int{-1, 0, 1, 2, 3, 8}
	})
}

func usesInserts(p *core.Program) bool {
	for _, text := range core.ModelAssumptions([]*core.Program{p}) {
		if strings.Contains(text, "slices.Insert") {
			return true
		}
	}
	return false
}

// Reports name the assumption wherever a model has one of the new bodies, also in
// a copy for one comparison and in a function that Vergo reached through a value.
func TestInsertAssumption(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]bool{"In": true, "InField": true, "Loop": true, "CompFn": true, "CompOrder": true, "CompSort": true, "CompFloat": true, "CompDropLen": true, "FnValue": true, "Same": false, "Sorted": false} {
		p := evalLoad(t, "./testdata/inserts", ".", name)
		q, _ := replayModel(t, p)
		if usesInserts(p) != want || usesInserts(q) != want {
			t.Errorf("%s: got %v and %v", name, usesInserts(p), usesInserts(q))
		}
	}
}

// Go may put the result in the memory of the argument, or not.
func TestInsertSharesMemory(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, name := range []string{"OldAfter", "OldTail", "NoneThenSet", "ManyThenSet", "SetThenOld", "Twice", "CompOld", "CompDrop", "CompSet", "CompSetNew", "Sub", "InSelf", "InPart"} {
		if _, err := core.Load("./testdata/inserts", ".", name); err == nil {
			t.Errorf("%s: accepted", name)
		}
	}
}
