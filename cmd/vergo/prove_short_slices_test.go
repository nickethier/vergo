package main

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const longSlicesSource = `package pay

type Item struct {
	Name  string
	Price int
}

type Shelf struct {
	Items []Item
	Label string
}

func (s *Shelf) Put(it Item) { s.Items = append(s.Items, it) }

func Add(xs []int, x int) []int { return append(xs, x) }

func Bits(words []uint64) int { return len(words) * 64 }

func Mark(xs []struct{}) []struct{} { return append(xs, struct{}{}) }
`

const longSlicesTests = `package pay

func RuleAddShortSlices(xs []int, x int) bool { return len(Add(xs, x)) == len(xs)+1 }

func RulePutShortSlices(s Shelf, it Item) bool {
	n := len(s.Items)
	s.Put(it)
	return len(s.Items) == n+1
}

func RuleBitsShortSlices(words []uint64) bool { return Bits(words) >= len(words) }

// Go can make a slice of empty structs of any length, so len(xs)+1 can wrap.
func RuleFalseMark(xs []struct{}) bool { return len(Mark(xs)) == len(xs)+1 }

// These need no limit, and must not say that they have one.
func RuleAddLast(xs []int, x int) bool  { return Add(xs, x)[len(xs)] == x }
func RuleAddMore(xs []int, x int) bool  { return len(Add(xs, x)) > len(xs) }
func RuleFalseAdd(xs []int, x int) bool { return len(Add(xs, x)) > len(xs)+1 }
func RuleFalseSum(xs []int, n int) bool { return len(xs)+n >= n }
`

// A number such as len(xs)+1 can wrap around only for slices that no computer can
// hold. A proof that assumes shorter ones says so.
func TestShortSliceRules(t *testing.T) {
	proveRules(t, longSlicesSource, longSlicesTests, 8)
}

// The number of a flag is 64 times the index of its word.
func TestFlagRules(t *testing.T) {
	proveRules(t, `package pay

import "math/bits"

type Flags struct{ words []uint64 }

func (f Flags) Has(i int) bool {
	return i >= 0 && i>>6 < len(f.words) && f.words[i>>6]&(1<<(i&63)) != 0
}

func (f Flags) First() int {
	for w := 0; w < len(f.words); w++ {
		if x := f.words[w]; x != 0 {
			return w<<6 + bits.TrailingZeros64(x)
		}
	}
	return -1
}
`, `package pay

func RuleFirstIsSetShortSlices(f Flags) bool { n := f.First(); return n == -1 || f.Has(n) }
func RuleFalseFirst(f Flags) bool            { n := f.First(); return n < 0 || f.Has(n+1) }
`, 2)
}

func TestShortenSlices(t *testing.T) {
	const most = "9223372036854775807"
	number := core.RenderValue{GoType: "int", Width: 64}
	text := core.RenderValue{GoType: "string", Max: most}
	none := core.RenderValue{GoType: "record:pay.None"}
	list := func(goType string, element core.RenderValue) core.RenderValue {
		return core.RenderValue{GoType: goType, Min: "0", Max: most, Element: &element}
	}
	record := func(fields ...core.RenderValue) core.RenderValue {
		v := core.RenderValue{GoType: "record:pay.Shelf"}
		for _, f := range fields {
			v.Fields = append(v.Fields, core.RenderBinder{Value: f})
		}
		return v
	}
	array := func(n string, element core.RenderValue) core.RenderValue {
		return core.RenderValue{GoType: "[" + n + "]", Min: n, Max: n, Element: &element}
	}
	for name, c := range map[string]struct {
		element core.RenderValue
		short   bool
	}{
		"numbers":          {number, true},
		"texts":            {text, true},
		"slices":           {list("[]record:pay.None", none), true},
		"structs":          {record(none, number), true},
		"arrays":           {array("2", number), true},
		"empty structs":    {none, false},
		"structs of those": {record(none), false},
		"empty arrays":     {array("0", number), false},
		"arrays of those":  {array("2", none), false},
	} {
		v := record(list("[]", c.element))
		if hasSlice(v) != c.short {
			t.Errorf("%s: %v", name, !c.short)
		}
		want := ruleRestrictions{slices: true}
		var emitted ruleRestrictions
		if short := want.bound(v.Fields[0].Value, &emitted) == longestSlice; short != c.short {
			t.Errorf("%s: short %v", name, short)
		}
	}
	entries := list("map[string]int", record(text, number))
	want := ruleRestrictions{slices: true}
	var emitted ruleRestrictions
	if want.bound(entries, &emitted) != most || want.bound(text, &emitted) != most || emitted.slices {
		t.Error("a map or a text got shorter")
	}
}

func TestAddsToLength(t *testing.T) {
	for model, want := range map[string]bool{
		"(BitVec.ofInt 64 (1 + (xs.length : Int))).toInt":                true,
		"(BitVec.ofInt 64 (n + ((f xs).length : Int))).toInt":            true,
		"(BitVec.ofInt 64 (-1 + (xs.length : Int))).toInt":               false,
		"(BitVec.ofInt 64 (s0 + 1)).toInt < (xs.length : Int)":           false,
		"(BitVec.ofInt 64 (s0 + 1)) (BitVec.ofInt 64 (1 + (xs.length)))": true,
		"(BitVec.ofInt 64 (1 + (xs.length":                               false,
	} {
		if addsToLength(model) != want {
			t.Errorf("%s: %v", model, !want)
		}
	}
}
