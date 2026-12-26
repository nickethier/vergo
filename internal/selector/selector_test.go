package selector

import (
	"slices"
	"strings"
	"testing"
)

func TestCompositeSelectors(t *testing.T) {
	name, args, ok := Parse("Dot[Tagged[Block[uint16], Code], [2]byte, []Word, map[bool]Count]")
	if !ok || name != "Dot" || !slices.Equal(args, []string{"Tagged[Block[uint16], Code]", "[2]byte", "[]Word", "map[bool]Count"}) {
		t.Fatalf("%q %q %t", name, args, ok)
	}
	for _, bad := range []string{
		"Dot[[01]byte]", "Dot[[-1]byte]", "Dot[[1+1]byte]", "Dot[[2]]", "Dot[[N]byte]",
		"Dot[Block[]]", "Dot[Block[uint8,]]", "Dot[Block[uint8]", "Dot[Block[uint8]]]",
		"Dot[Block[p.T]]", "Dot[Block[uint8]x]", "Dot[Block[_]]", "Dot[Block[/* */uint8]]",
		"Dot[" + strings.Repeat("[]", 40) + "byte]",
	} {
		if _, _, ok := Parse(bad); ok {
			t.Errorf("accepted %s", bad)
		}
	}
}

func TestBase(t *testing.T) {
	for name, want := range map[string]string{
		"Has": "Has", "Set.Has": "Set.Has", "Contains[[]string,string]": "Contains",
		"Set[string].Has": "Set.Has", "Pair[Set[int],[]Word].Swap": "Pair.Swap",
	} {
		if got := Base(name); got != want {
			t.Errorf("%s: got %s", name, got)
		}
	}
}
