package concat

import "testing"

func TestNative(t *testing.T) {
	const a, b, c, d = "π", "\x00\xff", "?", "z"
	if Pair(a, b) != a+b || Tri(a, b, c) != a+b+c || Chain(a, b) != a+b+"!" ||
		Group(a, b, c, d) != a+b+c+d || Size(a, b) != 5 || Shared(a, b) != a+b+"!" || !Fault(1) {
		t.Fatal("unexpected native result")
	}
	defer func() {
		if recover() == nil {
			t.Fatal("missing division panic")
		}
	}()
	Fault(0)
}
