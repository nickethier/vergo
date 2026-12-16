package clone

import (
	"maps"
	"testing"
)

func TestNativeClone(t *testing.T) {
	if maps.Clone[map[bool]uint64](nil) != nil {
		t.Fatal("nil became allocated")
	}
	for _, want := range []map[bool]uint64{{}, {false: 0, true: ^uint64(0)}} {
		src := make(map[bool]uint64)
		maps.Copy(src, want)
		dst := maps.Clone(src)
		if dst == nil || !maps.Equal(want, dst) {
			t.Fatalf("clone of %#v = %#v", src, dst)
		}
		dst[false] = 42
		delete(dst, true)
		if !maps.Equal(src, want) {
			t.Fatal("clone writes affected source")
		}
		src[true] = 1
		if !maps.Equal(dst, map[bool]uint64{false: 42}) {
			t.Fatal("source write affected clone")
		}
	}

	// A distinct map still shares the objects its elements point to.
	type refs map[bool]*int
	x := 1
	src := refs{true: &x}
	var dst refs = maps.Clone(src)
	if dst[true] != &x {
		t.Fatal("pointer identity changed")
	}
	*dst[true] = 2
	delete(dst, true)
	if src[true] != &x || x != 2 {
		t.Fatal("expected shared pointee and independent key sets")
	}
}
