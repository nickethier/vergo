package searches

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

// TestNativeSearches prints compiled Go observations for the differential test
// in internal/core. The long strings reach the vector code of the searches.
func TestNativeSearches(t *testing.T) {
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
		fmt.Printf("searches/%d %s\n", strconv.IntSize, data)
	}
	texts := []string{"", "a", ",", "=", "\n", "-", ".", ";", "a=b=c", "a,b;c\n", "\xff,\x00", "é.é", "\n\n", "x-y-z"}
	for _, n := range []int{15, 16, 17, 31, 33, 63, 65} {
		long := strings.Repeat("x", n)
		texts = append(texts, long, long+",;=\n-.", ","+long+"\n")
	}
	for _, s := range texts {
		show("Multiline", []any{Multiline(s)}, s)
		key, value, ok := Setting(s)
		show("Setting", []any{key, value, ok}, s)
		show("Lines", []any{Lines(s)}, s)
		show("Base", []any{Base(s)}, s)
		show("Dotted", []any{Dotted(s)}, s)
		show("Listed", []any{Listed(s)}, s)
		show("Both", []any{Both(s)}, s)
		show("Everywhere", []any{Everywhere(s)}, s)
		show("First", []any{First(s)}, s)
		show("Fields", []any{Fields(s)}, s)
		for _, c := range []byte{0, 'x', ',', 0xff} {
			show("Position", []any{Position(s, c)}, s, c)
		}
	}
}
