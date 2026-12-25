package texts

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
	"testing"
)

type row struct {
	Name    string
	In, Out []string // Strings as "s" and hexadecimal bytes, others as written in Go.
	Panic   bool
}

// TestNativeTexts prints compiled Go observations for the differential test
// in internal/core. The long strings reach the vector code of the searches.
func TestNativeTexts(t *testing.T) {
	words := func(values []any) (out []string) {
		for _, v := range values {
			if s, ok := v.(string); ok {
				out = append(out, fmt.Sprintf("s%x", s))
			} else {
				out = append(out, fmt.Sprint(v))
			}
		}
		return out
	}
	show := func(name string, out []any, in ...any) {
		data, err := json.Marshal(row{Name: name, In: words(in), Out: words(out)})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("texts/%d %s\n", strconv.IntSize, data)
	}
	const sentence = "a text that is longer than sixty-four bytes needs another algorithm"
	texts := []string{
		"", "a", "-", "--", "---", "----", "-----", "a-b--c", ":/", "://", "a://b", "a:/b://c://d", "::///", "a, b, c", ",, ,", ", ",
		"abcab", "abcabcab", "abcaabcab", "ababcabcab", "abcabd", "é", "\xc3", "\xa9\xc3\xa9", "\xc3\xc3\xa9\x00", sentence, "a text" + sentence + "a",
	}
	// Go changes the algorithm at the sizes of its vector registers, and after
	// many starts of a match that do not continue.
	for _, n := range []int{11, 15, 16, 29, 31, 32, 61, 63, 64, 65} {
		for _, start := range []string{"x", ":", "ab", "-:"} {
			long := strings.Repeat(start, n)[:n]
			texts = append(texts, long, long+"://", long+"--"+long+"abcab, é")
		}
	}
	for _, s := range texts {
		show("Absolute", []any{Absolute(s)}, s)
		scheme, rest, ok := Scheme(s)
		show("Scheme", []any{scheme, rest, ok}, s)
		show("At", []any{At(s)}, s)
		show("Accented", []any{Accented(s)}, s)
		show("Sentence", []any{Sentence(s)}, s)
		show("Both", []any{Both(s)}, s)
		if len(s) < 40 {
			show("Breaks", []any{Breaks(s)}, s)
			show("Fields", []any{Fields(s)}, s)
		}
	}
}

// TestIndexDefinition compares strings.Index with its assumed result on every
// string of two letters, and on long strings with a match at every position.
func TestIndexDefinition(t *testing.T) {
	first := func(s, text string) int {
		for i := range len(s) - len(text) + 1 {
			if s[i:i+len(text)] == text {
				return i
			}
		}
		return -1
	}
	check := func(s, text string) {
		if got, want := strings.Index(s, text), first(s, text); got != want {
			t.Fatalf("Index(%q, %q) = %d, want %d", s, text, got, want)
		}
	}
	letters := func(n int) (out []string) {
		for bits := range 1 << n {
			b := make([]byte, n)
			for i := range b {
				b[i] = 'a' + byte(bits>>i&1)
			}
			out = append(out, string(b))
		}
		return out
	}
	for n := 2; n <= 5; n++ {
		for _, text := range letters(n) {
			for m := range 11 {
				for _, s := range letters(m) {
					check(s, text)
				}
			}
		}
	}
	for _, n := range []int{2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100} {
		text := strings.Repeat("a", n-1) + "b"
		for size := range 200 {
			for _, fill := range []string{"a", "x", "ab"} {
				s := strings.Repeat(fill, size)[:size]
				check(s, text)
				check(s+text, text)
				check(s+text+s, text)
			}
		}
	}
}
