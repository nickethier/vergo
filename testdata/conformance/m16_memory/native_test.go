package memory

import (
	"encoding/json"
	"fmt"
	"runtime"
	"strconv"
	"testing"
)

func TestNativeMemory(t *testing.T) {
	for _, name := range []string{"Meta.Copy", "Cell.CopyField", "Same", "Update"} {
		for _, ids := range [][2]uint64{{0, 0}, {7, 0}, {0, 8}, {7, 7}, {7, 8}, {8, 7}} {
			for _, equal := range []bool{false, true} {
				a, b := ids[0], ids[1]
				x, y := Cell{^uint64(0), 11}, Cell{17, 22}
				if equal {
					y = x
				}
				before := []uint64{x.N, uint64(x.Tag), y.N, uint64(y.Tag)}
				ptr := func(i uint64, p *Cell) *Cell {
					if i == 0 {
						return nil
					}
					return p
				}
				p, q := ptr(a, &x), ptr(b, &y)
				if a == b {
					q = p
				}
				var same, panicked bool
				var n uint64
				func() {
					defer func() {
						if r := recover(); r != nil {
							if _, ok := r.(runtime.Error); !ok {
								panic(r)
							}
							panicked = true
						}
					}()
					switch name {
					case "Meta.Copy":
						m, d := meta(x), meta(y)
						src, dst := &m, &d
						if p == nil {
							src = nil
						}
						if q == nil {
							dst = nil
						} else if p == q {
							dst = src
						}
						src.Copy(dst)
						if *dst != meta(x) || *src != meta(x) {
							t.Fatal("bad native copy")
						}
						y = x
					case "Cell.CopyField":
						p.CopyField(q)
					case "Same":
						same = Same(p, q)
					case "Update":
						same, n = Update(p, q, 3)
					}
				}()
				if p != nil && p == q {
					y = x
				}
				after := []uint64{x.N, uint64(x.Tag), y.N, uint64(y.Tag)}
				if panicked && (x.N != before[0] || y.N != before[2]) {
					t.Fatal("write before panic")
				}
				data, err := json.Marshal(struct {
					Name          string
					A, B          uint64
					Before, After []uint64
					Same, Panic   bool
					N             uint64
				}{name, a, b, before, after, same, panicked, n})
				if err != nil {
					t.Fatal(err)
				}
				fmt.Printf("pair/%d %s\n", strconv.IntSize, data)
			}
		}
	}
}

func meta(x Cell) Meta { return Meta{uint32(x.Tag), Bucket{x.N, 42}, x.N} }
