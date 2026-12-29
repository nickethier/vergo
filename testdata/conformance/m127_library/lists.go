package library

import (
	"slices"
	"sort"
	"strings"
	"unicode"
)

// words gives strings of one character.
func words(s string) []string {
	var out []string
	for i := range len(s) {
		out = append(out, s[i:i+1])
	}
	return out
}

func bytesOf(s string) []int {
	out := []int{}
	for i := range len(s) {
		out = append(out, int(s[i]))
	}
	return out
}

func Reversed(s string) string {
	parts := words(s)
	slices.Reverse(parts)
	return strings.Join(parts, "")
}

func Turned(s string) []int {
	xs := bytesOf(s)
	sort.Ints(xs)
	slices.Reverse(xs)
	return xs
}

// Unique has every character once.
func Unique(s string) string {
	parts := words(s)
	slices.Sort(parts)
	return strings.Join(slices.Compact(parts), "")
}

// Runs leaves out a number that repeats the one before it.
func Runs(s string) []int { return slices.Compact(bytesOf(s)) }

func SearchInt(s string) (int, int) {
	xs := bytesOf(s)
	sort.Ints(xs)
	return sort.SearchInts(xs, '5'), sort.SearchInts(xs, 200)
}

func SearchString(s string) int {
	parts := words(s)
	sort.Strings(parts)
	return sort.SearchStrings(parts, "5")
}

func SearchFloat(s string) int { return sort.SearchFloat64s(Ordered(numbers(s)), 2) }

func Shown(r rune) (bool, bool) { return unicode.IsPrint(r), unicode.IsGraphic(r) }

func Kana(r rune) bool { return unicode.In(r, unicode.Hiragana, unicode.Katakana) }

// Backwards leaves its argument alone.
func Backwards(xs []int) []int {
	out := slices.Clone(xs)
	slices.Reverse(out)
	return out
}

func Steps(xs []int) []int { return slices.Compact(slices.Clone(xs)) }
