package unwind

import (
	"fmt"
	"testing"
)

func observe(fn func(*uint64, uint64, bool) uint64, before, code uint64, fail bool) (panicked bool, payload, result, after uint64) {
	defer func() {
		if v := recover(); v != nil {
			panicked = true
			payload = v.(uint64)
		}
		after = before
	}()
	result = fn(&before, code, fail)
	return
}

func TestNativeUnwind(t *testing.T) {
	for name, fn := range map[string]func(*uint64, uint64, bool) uint64{"Cleanup": Cleanup, "Recover": Recover} {
		for _, before := range []uint64{0, 11, ^uint64(0)} {
			for _, code := range []uint64{0, 4, ^uint64(0)} {
				for _, fail := range []bool{false, true} {
					panicked, payload, result, after := observe(fn, before, code, fail)
					fmt.Println("unwind", name, before, code, fail, panicked, payload, result, after)
				}
			}
		}
	}
}
