package core

import (
	"os"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

// The same addition and true/false choice pass through three distinct
// environments. An update on the first edge must not leak to the second.
func TestSharedSSAPaths(t *testing.T) {
	dir := t.TempDir()
	for name, body := range map[string]string{
		"go.mod": testutil.GoMod("example.org/paths"),
		"paths.go": `package paths

func Plain(x uint64, pick bool) uint64 {
	if pick {
		x += 2
	}
	return x + 1
}
func Deferred(x *uint64, pick bool) uint64 {
	defer func() { *x += 1 }()
	if pick {
		*x += 2
	}
	return *x + 1
}
func Count(m map[bool]uint64, pick bool) uint64 {
	m[pick] += 2
	return m[true] + 1
}
func Window(x []uint64) []uint64 {
	if len(x)+1 > cap(x) {
		return x
	}
	return x[:len(x)+1]
}
func MapDiv(m map[bool]uint64, n uint64) uint64 { return m[true] / n }
func DeferDiv(x *uint64, n uint64) uint64       { defer func() { *x /= n }(); return *x }
func SliceSub(x []uint64) []uint64              { return x[:len(x)-1] }
`,
	} {
		if err := os.WriteFile(dir+"/"+name, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ps, err := LoadRoots(dir, ".", []string{"Plain", "Deferred", "Count", "Window"})
	if err != nil {
		t.Fatal(err)
	}
	for _, p := range ps {
		if _, err := Render(p, "auto"); err != nil {
			t.Fatalf("%s: %v", p.Function, err)
		}
	}
	for _, pick := range []uint64{0, 1} {
		x := Value{Word: ^uint64(0)}
		flag := Value{Word: pick}
		counts := Value{Fields: []Value{{}, {}, {Word: 1}, x}}
		empty := Value{Fields: make([]Value, 4)}
		for i, args := range [][]Value{
			{x, flag},                            // plain
			{x, flag},                            // deferred
			{{Word: 1}, {}, counts, empty, flag}, // map, no observer
		} {
			out, err := Eval(ps[i], args)
			if err != nil {
				t.Fatal(err)
			}
			want := 2 * pick
			if ps[i].HasUnwind() {
				if out[0].Word != 0 || out[2].Word != want || out[3].Word != want {
					t.Fatalf("deferred pick=%d: %v", pick, out)
				}
			} else if out[0].Word != want {
				t.Fatalf("%s pick=%d: %v", ps[i].Function, pick, out)
			}
		}
		buf := []uint64{7, 9}
		out, err := Eval(ps[3], []Value{{Slice: buf[: 1 : 1+pick]}})
		if err != nil || len(out[0].Slice) != int(1+pick) {
			t.Fatalf("window pick=%d: %v %v", pick, out, err)
		}
	}
	for _, name := range []string{"MapDiv", "DeferDiv", "SliceSub"} {
		if _, err := Load(dir, ".", name); err == nil {
			t.Errorf("accepted unsupported %s", name)
		}
	}
}
