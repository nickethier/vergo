package itf

import (
	"math/big"
	"strconv"
	"strings"
	"unicode"
)

// Format writes a value of a trace much as Quint does, as in
// {id: 1, peers: Set("a", "b")}. String-keyed maps look like records, because
// a trace does not tell them apart.
func Format(v any) string {
	var b strings.Builder
	formatTo(&b, v)
	return b.String()
}

func formatTo(b *strings.Builder, v any) {
	list := func(before string, elements []any, after string) {
		b.WriteString(before)
		for i, e := range elements {
			if i > 0 {
				b.WriteString(", ")
			}
			formatTo(b, e)
		}
		b.WriteString(after)
	}
	switch x := v.(type) {
	case []any:
		list("[", x, "]")
	case Set:
		list("Set(", x.Elements, ")")
	case Tuple:
		list("(", x.Elements, ")")
	case Variant:
		b.WriteString(x.Tag)
		if t, ok := x.Value.(Tuple); ok {
			if len(t.Elements) > 0 {
				list("(", t.Elements, ")")
			}
			return
		}
		list("(", []any{x.Value}, ")")
	case map[string]any:
		b.WriteByte('{')
		for i, k := range sortedKeys(x) {
			if i > 0 {
				b.WriteString(", ")
			}
			name := k
			if !plainKey(k) {
				name = strconv.Quote(k)
			}
			b.WriteString(name + ": ")
			formatTo(b, x[k])
		}
		b.WriteByte('}')
	case Map:
		b.WriteString("Map(")
		for i, entry := range x.Entries {
			if i > 0 {
				b.WriteString(", ")
			}
			formatTo(b, entry.Key)
			b.WriteString(" -> ")
			formatTo(b, entry.Value)
		}
		b.WriteByte(')')
	case *big.Int:
		b.WriteString(x.String())
	default:
		b.WriteString(formatValue(v))
	}
}

func plainKey(key string) bool {
	for i, c := range key {
		if c != '_' && !unicode.IsLetter(c) && (i == 0 || !unicode.IsDigit(c)) {
			return false
		}
	}
	return key != ""
}
