package guards

import "testing"

func TestNativeStorageWrap(t *testing.T) {
	s := []uint64{42}
	for _, f := range []func([]uint64) []uint64{Wrap, WrapReverse} {
		if x := f(s); len(x) != 1 || &x[0] != &s[0] || x[0] != 42 {
			t.Fatalf("wrapped comparison %v", x)
		}
		if x := f([]uint64{}); len(x) != 0 || cap(x) != 0 {
			t.Fatalf("empty slice %v", x)
		}
	}
	for _, f := range []func([]uint64) []uint64{WrapOpposite, WrapTwice} {
		if x := f(s); len(x) != 0 || cap(x) != 1 || x[:1][0] != 42 {
			t.Fatalf("wrapped bound %v", x)
		}
	}
	for _, f := range []func([]uint64) []uint64{WrapWindow, WrapAllocation} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatal("expected a bounds panic")
				}
			}()
			f(s)
		}()
	}
}
