package compare44

import (
	"cmp"
	"fmt"
	"strconv"
	"strings"
	"testing"
)

func TestNative(t *testing.T) {
	prefix := strings.Repeat("a", 32)
	for _, pair := range [][2]string{
		{"", ""}, {"", "\x00"}, {"a\x00", "a"}, {"a\x00b", "a\x00c"},
		{"\x7f", "\x80"}, {"\xff", "\ufffd"}, {"\xc0", "\xc1"}, {"π", "π"},
		{prefix + "\xff", prefix + "\x00"}, {prefix, prefix + "x"},
	} {
		a, b := pair[0], pair[1]
		result := strings.Compare(a, b)
		if got := cmp.Compare(a, b); got != result {
			t.Fatalf("%x vs %x: cmp.Compare = %d, strings.Compare = %d", a, b, got, result)
		}
		fmt.Printf("compare/%d %x/%x/%d\n", strconv.IntSize, a, b, result)
	}
}
