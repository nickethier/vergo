package failure

import (
	"encoding/json"
	"fmt"
	"strconv"
	"testing"
)

func snapshot(m map[bool]uint64) [4]uint64 {
	var s [4]uint64
	for i, k := range []bool{false, true} {
		if v, ok := m[k]; ok {
			s[2*i] = 1
			s[2*i+1] = v
		}
	}
	return s
}

func TestNativeMaps(t *testing.T) {
	for _, name := range []string{"Risky", "LateWrite"} {
		for _, pair := range [][2]uint64{{0, 0}, {0, 1}, {1, 0}, {1, 1}, {1, 2}} {
			for _, key := range []bool{false, true} {
				for _, full := range []bool{false, true} {
					a, b := pair[0], pair[1]
					x := map[bool]uint64{false: 0}
					if full {
						x[true] = ^uint64(0)
					}
					y := map[bool]uint64{true: 0}
					if a == 0 {
						x = nil
					}
					if b == 0 {
						y = nil
					}
					before := [2][4]uint64{snapshot(x), snapshot(y)}
					if a == b {
						y = x
					}
					var panicked bool
					d := uint64(0)
					if key {
						d = 1
					}
					var n uint64
					func() {
						defer func() {
							if r := recover(); r != nil {
								if name == "Risky" && x != nil && d != 0 || name == "LateWrite" && (!key || x != nil && y != nil) {
									panic(r)
								}
								panicked = true
							}
						}()
						if name == "Risky" {
							n = Risky(x, d)
						} else {
							LateWrite(x, y, key)
						}
					}()
					after := [2][4]uint64{snapshot(x), snapshot(y)}
					raw, err := json.Marshal(struct {
						Name          string
						A, B          uint64
						Key           bool
						Before, After [2][4]uint64
						N             uint64
						Panic         bool
					}{name, a, b, key, before, after, n, panicked})
					if err != nil {
						t.Fatal(err)
					}
					fmt.Printf("map/%d %s\n", strconv.IntSize, raw)
				}
			}
		}
	}
}
