package frames

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func observe(f func(uint16, uint8, uint8) uint8, n uint16, x, d uint8) (result uint8, panicked bool) {
	defer func() { panicked = recover() != nil }()
	return f(n, x, d), false
}

func TestNativeFrames(t *testing.T) {
	emit := func(name string, args, want []uint64, visits int, panic bool) {
		t.Helper()
		row, err := json.Marshal(struct {
			Name       string
			Args, Want []uint64
			Visits     int
			Panic      bool
		}{name, args, want, visits, panic})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("frame/%d %s\n", strconv.IntSize, row)
	}
	for _, x := range []uint8{0, 1, 255} {
		for name, fn := range map[string]func(uint8) uint8{"Inline": Inline, "Direct": Direct, "Callback": Callback, "Forward[uint8]": Forward[uint8]} {
			got := fn(x)
			if got != Inline(x) {
				t.Fatal("specialization")
			}
			emit(name, []uint64{uint64(x)}, []uint64{uint64(got)}, 0, false)
		}
		a, b := Mixed(x, 65535)
		if a != Inline(x) || b != 0 {
			t.Fatal("mixed specialization")
		}
		emit("Mixed", []uint64{uint64(x), 65535}, []uint64{uint64(a), uint64(b)}, 0, false)
	}
	if !Contains([]uint64{2, 4}, 4) || Contains([]uint64{2, 4}, 5) {
		t.Fatal("legacy scan")
	}
	for _, v := range [][3]uint8{{0, 1, 0}, {0, 4, 2}, {1, 2, 0}, {2, 255, 1}, {3, 12, 2}} {
		n, x, d := uint16(v[0]), v[1], v[2]
		args := []uint64{uint64(n), uint64(x), uint64(d)}
		want, fail := observe(Iterative, n, x, d)
		compared, panicked := observe(func(n uint16, x, d uint8) uint8 {
			if Compared(n, x, d) {
				return 1
			}
			return 0
		}, n, x, d)
		if panicked != fail || !fail && (compared == 1) != (want == d) {
			t.Fatal("comparison mismatch")
		}
		emit("Compared", args, []uint64{uint64(compared)}, int(n)+1, panicked)
		for name, f := range map[string]func(uint16, uint8, uint8) uint8{"Iterative": Iterative, "Recursive": Recursive, "Wrapped": Wrapped, "Permuted": Permuted, "Guarded": Guarded} {
			a, b := n, x
			if name == "Permuted" {
				a, b = uint16(x), uint8(n)
			}
			got, p := observe(f, a, b, d)
			if name != "Guarded" && (got != want || p != fail) {
				t.Fatal("recursive mismatch")
			}
			visits := int(n) + 1
			if name == "Guarded" && p {
				visits = 0
			}
			emit(name, []uint64{uint64(a), uint64(b), uint64(d)}, []uint64{uint64(got)}, visits, p)
		}

		// Each iteration costs one outer and two inner visits.
		// Only a completed outer loop runs its final exit test.
		outer, fault := observe(OuterLoop, n, x, d)
		for name, f := range map[string]func(uint16, uint8, uint8) uint8{"OuterLoop": OuterLoop, "OuterTail": OuterTail, "CheckedContinuation": CheckedContinuation, "Discard": Discard} {
			got, p := observe(f, n, x, d)
			if p != fault || !p && (name == "Discard" && got != x || name != "Discard" && got != outer) {
				t.Fatal("loop call mismatch")
			}
			visits := 3*int(n) + 1
			if p {
				visits = 3
			}
			emit(name, args, []uint64{uint64(got)}, visits, p)
		}
		cb := []uint64{uint64(CallbackLoop(n, x))}
		if NestedCallback(n, x) != uint8(cb[0]) {
			t.Fatal("callback mismatch")
		}
		emit("CallbackLoop", args[:2], cb, int(n)+1, false)
		emit("NestedCallback", args[:2], cb, 3*int(n)+1, false)
	}
}
