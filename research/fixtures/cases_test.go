package fixtures

import "testing"

func TestWitnesses(t *testing.T) {
	max := ^uint64(0)
	if Fits(100, 90, max) || !FitsWrap(100, 90, max) || !FitsRewrite(100, 90, 10) {
		t.Fatal("capacity")
	}
	if Sum8(24) != 20 || LowerBound([]uint64{1, 3, 3, 9}, 3) != 1 || LowerBound(nil, 3) != 0 {
		t.Fatal("loops")
	}
	x, y := uint64(10), uint64(10)
	if Touch(&x, &x) != 11 || Touch(&x, &y) != 10 {
		t.Fatal("pointer")
	}
	for _, capA := range []int{1, 2} {
		v := []uint64{1, 2}
		got := AppendRead(v[:1:capA], v[1:])
		if (capA == 1 && got != 2) || (capA == 2 && got != 9) {
			t.Fatal("append", capA, got)
		}
	}
	p := Pool{1, max}
	if q, ok := Move(p, 1); ok || q != p {
		t.Fatal("rejection")
	}
	if q, ok := Move(Pool{3, 4}, 2); !ok || q != (Pool{1, 6}) {
		t.Fatal("move")
	}
	src := []uint64{max}
	out := Twice(src)
	if out[0] != max-1 || Twice(nil) == nil {
		t.Fatal("twice")
	}
	out[0] = 0
	if src[0] != max {
		t.Fatal("alias")
	}
}

func TestQuot(t *testing.T) {
	if Quot(7, 2) != 3 {
		t.Fatal("quotient")
	}
	defer func() {
		if recover() == nil {
			t.Fatal("expected panic")
		}
	}()
	Quot(1, 0)
}
