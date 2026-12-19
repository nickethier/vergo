package core_test

import (
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Resume the same caller suffix through two exits of a mutable closure.
// A helper must see the original box with the updated receiver on each path.
func TestDynamicFrameComposition(t *testing.T) {
	enterProbeModule(t, `package main

type Reader interface{ Read() uint64 }
type Cell struct{ N uint64 }

func (p *Cell) Read() uint64 { return p.N }
func read(r Reader) uint64   { return r.Read() }
func counter(n uint64) (func(uint64) uint64, func() uint64) {
	return func(step uint64) uint64 {
		if step == 0 {
			n++
			return n
		}
		n += step
		return n
	}, func() uint64 { return n }
}
func Observe(n, step uint64) (uint64, uint64) {
	add, peek := counter(n)
	p := &Cell{n}
	var r Reader = p
	before := read(r)
	add(step)
	p.N = peek()
	return before, read(r)
}
func main() {
	for _, n := range []uint64{7, ^uint64(0)} {
		for _, step := range []uint64{0, 3} {
			x, y := Observe(n, step)
			println(n, step, x, y)
		}
	}
}
`)
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", ".", "Observe")
			q, model := replayModel(t, p)
			raw, err := exec.Command("go", "run", ".").CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			rows := strings.Split(strings.TrimSpace(string(raw)), "\n")
			if len(rows) != 4 {
				t.Fatalf("unexpected native rows %q", raw)
			}
			var examples strings.Builder
			for _, row := range rows {
				var n, step, x, y uint64
				if _, err := fmt.Sscan(row, &n, &step, &x, &y); err != nil {
					t.Fatal(err)
				}
				for _, program := range []*core.Program{p, q} {
					got, err := core.Eval(program, []core.Value{{Word: n}, {Word: step}})
					if err != nil || len(got) != 2 || got[0].Word != x || got[1].Word != y {
						t.Fatalf("native %s, modeled %v: %v", row, got, err)
					}
				}
				oracleExample(&examples, fmt.Sprintf("%d %d", n, step), fmt.Sprintf("(%d,%d)", x, y))
			}
			checkOracleLean(t, model, examples.String())
		})
	}
}
