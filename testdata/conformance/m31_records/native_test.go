package records

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeMeter(t *testing.T) {
	for _, n := range []uint64{0, 7, 1 << 32, ^uint64(0)} {
		for _, enabled := range []bool{false, true} {
			m := Meter{Counters{Pair{n, 11}, 13}, 17}
			got := m.Tick(enabled)
			fmt.Printf("meter/%d %d %t %d %d %d %d %d\n", strconv.IntSize, n, enabled, got, m.Read(), m.Backup, m.Label, m.ID)
		}
	}
}
