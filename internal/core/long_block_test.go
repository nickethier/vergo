package core

import (
	"fmt"
	"regexp"
	"strings"
	"testing"
)

// The model of a long block has each check once, and none that is always true.
// A check that can fail stays, also if one with another list or index is there.
func TestLongBlockChecks(t *testing.T) {
	const long, short = 12, 3
	var src strings.Builder
	src.WriteString("package p\n")
	for _, n := range []int{long, short} {
		fmt.Fprintf(&src, "func copy%d(a [16]byte, xs, ys []byte, i int) []byte {\n\tto := append([]byte(nil), xs...)\n", n)
		for k := range n {
			fmt.Fprintf(&src, "\tto[%d] = a[%d] ^ a[%d] ^ ys[i]\n", k, k, k+1)
		}
		src.WriteString("\treturn to\n}\n")
	}
	dir := writeModule(t, map[string]string{"p.go": src.String()})
	for _, n := range []int{long, short} {
		p, err := Load(dir, ".", fmt.Sprintf("copy%d", n))
		if err != nil {
			t.Fatal(err)
		}
		if p.HasLongBlock() != (n == long) {
			t.Errorf("copy%d: long block: %v", n, p.HasLongBlock())
		}
		model, err := Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		_, code, _ := strings.Cut(model, "def implementation")
		code, _, _ = strings.Cut(code, "-- Agreement certificate")
		array, unknown := strings.Count(code, "< (16 : Int)"), len(regexp.MustCompile(`∧ [^∧]*\bi\w*\)?(\.toInt)? < `).FindAllString(code, -1))
		if n == long && (array != 0 || unknown != 1) || n == short && (array == 0 || unknown != n) {
			t.Errorf("copy%d: %d checks of the array and %d of the unknown index", n, array, unknown)
		}
		for k := range n {
			if !strings.Contains(code, fmt.Sprintf("0 ≤ %[1]d ∧ %[1]d < (", k)) {
				t.Errorf("copy%d: no check for the write to %d", n, k)
			}
		}
	}
}
