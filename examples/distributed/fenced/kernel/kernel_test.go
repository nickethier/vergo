package kernel

import (
	"math"
	"testing"
)

func TestNext(t *testing.T) {
	for _, c := range []struct{ epoch, want uint64 }{
		{0, 1},
		{math.MaxUint64 - 1, math.MaxUint64},
		{math.MaxUint64, math.MaxUint64},
	} {
		if got := Next(c.epoch); got != c.want {
			t.Errorf("Next(%d) = %d, want %d", c.epoch, got, c.want)
		}
	}
}

func TestAccept(t *testing.T) {
	for _, c := range []struct {
		token, high uint64
		want        bool
	}{
		{0, 0, false},
		{1, 0, true},
		{1, 2, false},
		{2, 2, true},
		{math.MaxUint64, math.MaxInt64, true},
	} {
		if got := Accept(c.token, c.high); got != c.want {
			t.Errorf("Accept(%d, %d) = %t, want %t", c.token, c.high, got, c.want)
		}
	}
}
