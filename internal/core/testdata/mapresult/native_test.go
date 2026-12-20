package mapresult

import "testing"

func TestNativeResults(t *testing.T) {
	if Copy(nil) != nil || Choose(nil, true) != nil || Choose(nil, false) != nil {
		t.Fatal("nil became allocated")
	}
	if Copy(map[bool]*uint64{}) == nil {
		t.Fatal("empty became nil")
	}
	x := uint64(7)
	m := map[bool]*uint64{false: nil, true: &x}
	dst := Copy(m)
	if p, ok := dst[false]; !ok || p != nil || dst[true] != &x {
		t.Fatal("incorrect pointer or presence")
	}
	delete(dst, false)
	*dst[true] = 9
	if _, ok := m[false]; !ok || *m[true] != 9 {
		t.Fatal("lost independent keys or shared pointee")
	}
	for _, alias := range []bool{true, false} {
		src := map[bool]uint64{false: 0, true: 7}
		got := Choose(src, alias)
		if v, ok := got[false]; !ok || v != 0 || got[true] != 7 {
			t.Fatal("copy")
		}
		delete(got, true)
		if _, present := src[true]; present == alias {
			t.Fatal("wrong identity")
		}
	}
}

func TestNativeRemove(t *testing.T) {
	for _, shared := range []bool{false, true} {
		a, b := map[bool]uint64{true: 7}, map[bool]uint64{true: 8}
		if shared {
			b = a
		}
		out := Remove(a, b)
		out[false] = 42
		if _, ok := a[true]; ok == shared || b[false] != 42 || (a[false] == 42) != shared {
			t.Fatal("wrong alias")
		}
	}
}
