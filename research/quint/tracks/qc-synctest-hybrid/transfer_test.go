package hybrid

import (
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
)

// This Go-only control distinguishes serial replay from scheduler sampling.
// Neither mode can stop the fixture at its internal runtime.Gosched call.
func TestTransferProbe(t *testing.T) {
	const trials = 256
	for _, mode := range []struct {
		name       string
		serialized bool
		variant    transfer.Variant
	}{
		{"clean_batch", false, transfer.Clean},
		{"mutant_serial", true, transfer.MutantLockGapTOCTOU},
		{"mutant_batch", false, transfer.MutantLockGapTOCTOU},
	} {
		t.Run(mode.name, func(t *testing.T) {
			var hits int
			start := time.Now()
			synctest.Test(t, func(t *testing.T) {
				for range trials {
					l := transfer.NewVariant(10, 0, mode.variant)
					go l.Reserve("a", 6)
					if mode.serialized {
						synctest.Wait()
					}
					go l.Reserve("b", 6)
					synctest.Wait()
					if s := l.Snapshot(); s.Reserved > s.Pool.A {
						hits++
					}
				}
			})
			t.Logf("over-reservations=%d/%d wall=%s", hits, trials, time.Since(start))
			if (mode.serialized || mode.variant == transfer.Clean) && hits != 0 {
				t.Fatalf("unexpected over-reservation in %s", mode.name)
			}
		})
	}
}
