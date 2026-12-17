package guards

import "testing"

func TestNativeGuards(t *testing.T) {
	minInt := -MaxInt - 1
	if E([]uint64{9}) != minInt || E([]uint64{3}) != 0 {
		t.Fatal("scan result")
	}
	w, b := []uint64{9}, []uint64{9}
	W(w, MaxInt)
	B(b, MaxInt, false)
	if w[0] != uint64(minInt) || w[0] != b[0] {
		t.Fatalf("writes %v %v", w, b)
	}
	if x := Wrap([]uint64{42}); len(x) != 1 || x[0] != 42 {
		t.Fatalf("storage %v", x)
	}
}
