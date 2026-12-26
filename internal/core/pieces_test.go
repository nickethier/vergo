package core_test

import (
	"math/rand/v2"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/pieces"
)

// Compare compiled Go, the evaluator and Lean for texts that code or the
// standard library builds in pieces.
func TestPieces(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	functions := map[string]any{
		"Lines": pieces.Lines, "Snake": pieces.Snake, "Both": pieces.Both, "Again": pieces.Again,
		"Grown": pieces.Grown, "Helped": pieces.Helped, "Join": pieces.Join, "Lower": pieces.Lower,
		"Upper": pieces.Upper, "Slug": pieces.Slug, "Replaced": pieces.Replaced, "Repeated": pieces.Repeated,
		"Words": pieces.Words, "Squeezed": pieces.Squeezed, "Letters": pieces.Letters, "Runes": pieces.Runes,
		"Text": pieces.Text, "Character": pieces.Character, "Letter": pieces.Letter, "Wide": pieces.Wide,
		"Reversed": pieces.Reversed, "Short": pieces.Short, "SameNames": pieces.SameNames,
	}
	compareFunctions(t, "./testdata/pieces", functions, func(typ reflect.Type) any {
		switch typ {
		case reflect.TypeFor[int]():
			return []int{-1, 0, 1, 3}
		case reflect.TypeFor[int64]():
			return []int64{-1, 'é', 1<<32 + 'a'}
		case reflect.TypeFor[uint8]():
			return []uint8{'a', 0xe9}
		case reflect.TypeFor[rune]():
			return []rune{-1, 0, 'a', 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff, 0x10000, 0x10ffff, 0x110000}
		case reflect.TypeFor[[]rune]():
			return [][]rune{nil, {'a', 'é', '€', '😀'}, {-1, 0xdc00, 'b'}}
		case reflect.TypeFor[string]():
			return []string{"", "ab", " A  bC ", "É\xffab", "\u2003ab"}
		}
		return [][]string{nil, {"a"}, {"", "É", "b\xff"}}
	})
}

// The evaluator runs the same model as Lean, but fast enough for many texts.
func TestPiecesAgainstGo(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	random := rand.New(rand.NewPCG(9, 8))
	alphabet := []string{"a", "b", "ab", "Z", " ", "\t", "é", "É", "İ", "ß", "€", "\u0085", "\u2028", "😀", "\xff", "\xe2\x82", "\xed\xa0\x80", "\x00"}
	for name, f := range map[string]func(string) any{
		"Snake": func(s string) any { return pieces.Snake(s) }, "Lower": func(s string) any { return pieces.Lower(s) },
		"Upper": func(s string) any { return pieces.Upper(s) }, "Slug": func(s string) any { return pieces.Slug(s) },
		"Replaced": func(s string) any { return pieces.Replaced(s) }, "Words": func(s string) any { return pieces.Words(s) },
		"Squeezed": func(s string) any { return pieces.Squeezed(s) }, "Letters": func(s string) any { return pieces.Letters(s) },
		"Runes": func(s string) any { return pieces.Runes(s) }, "Reversed": func(s string) any { return pieces.Reversed(s) },
	} {
		p := evalLoad(t, "./testdata/pieces", ".", name)
		for range 60 {
			var b strings.Builder
			for range random.IntN(24) {
				b.WriteString(alphabet[random.IntN(len(alphabet))])
			}
			in, _ := encodeValue(reflect.ValueOf(b.String()))
			want, _ := encodeValue(reflect.ValueOf(f(b.String())))
			got, err := core.EvalFuel(p, []core.Value{in}, 10000)
			if err != nil || !sameValues(got, []core.Value{want}) {
				t.Fatalf("%s(%q): got %v, %v, want %v", name, b.String(), got, err, want)
			}
		}
	}
}
