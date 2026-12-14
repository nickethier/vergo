package scalars

import (
	"math"
	"math/bits"
	"testing"
)

func TestCapacity(t *testing.T) {
	values := []uint64{0, 1, 2, 90, 100, math.MaxUint64 - 1, math.MaxUint64}
	for _, ceiling := range values {
		for _, allocated := range values {
			for _, sought := range values {
				sum, carry := bits.Add64(allocated, sought, 0)
				fits := carry == 0 && sum <= ceiling
				if Fits(ceiling, allocated, sought) != fits || FitsRewrite(ceiling, allocated, sought) != fits {
					t.Fatalf("expected Fits and FitsRewrite(%d, %d, %d) to return %t", ceiling, allocated, sought, fits)
				}
				want := min(sought, ceiling-min(allocated, ceiling))
				if got := Grant(ceiling, allocated, sought); got != want {
					t.Fatalf("Grant(%d, %d, %d) = %d, want %d", ceiling, allocated, sought, got, want)
				}
			}
		}
	}
	if !FitsWrap(100, 90, math.MaxUint64) || Fits(100, 90, math.MaxUint64) {
		t.Fatal("expected wrapping addition to accept the invalid request")
	}
}

func TestQuot(t *testing.T) {
	if Quot(7, 2) != 3 || Quot(0, 3) != 0 || Quot(math.MaxUint64, 1) != math.MaxUint64 {
		t.Fatal("incorrect quotient")
	}
	defer func() {
		if recover() == nil {
			t.Fatal("expected division by zero to panic")
		}
	}()
	//lint:ignore SA4017 Quot(7, 0) is an intentional division-by-zero panic probe.
	Quot(7, 0)
}
