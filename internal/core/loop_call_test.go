package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/looporacle"
)

func TestLoopCallOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	// The native oracle uses only fixed-width integers.
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, "./testdata/looporacle", ".", "Cascade")
			if p.Bits != bits {
				t.Fatalf("unexpected width %d", p.Bits)
			}
			restored, model := replayModel(t, p)
			var probes strings.Builder
			for n := 0; n <= 7; n++ {
				visits := n + 1
				for i := 0; i < n; i++ {
					if i != 1 {
						visits += i + 1
					}
				}
				for _, x := range []uint64{2, ^uint64(1)} {
					want := looporacle.Cascade(uint8(n), x)
					for _, q := range []*core.Program{p, restored} {
						checkLoopBudget(t, q, visits, fields(uint64(n), x).Fields, want)
					}
					if n <= 4 {
						oracleExample(&probes, fmt.Sprintf("%d %d %d", n, x, visits), fmt.Sprintf(".done %d", want))
						oracleExample(&probes, fmt.Sprintf("%d %d %d", n, x, visits-1), ".exhausted")
					}
				}
			}
			discarded := evalLoad(t, "./testdata/looporacle", ".", "Discard")
			checkLoopBudget(t, discarded, 3+3+2, fields(2).Fields, uint64(looporacle.Discard(2)))
			checkOracleLean(t, model, probes.String())
		})
	}
}

func TestLoopCallBoundary(t *testing.T) {
	enterProbeModule(t, `package probe
func spin(n uint16) uint16 {for n!=0{n--};return n}
func risky(n,d uint16) uint16 {for n!=0{n=n/d};return n}
func two(n uint16) uint16 {for n!=0{spin(n);spin(n);n--};return n}
func before(n uint16) uint16 {x:=spin(n);for n!=0{n--};return x}
func both(n uint16) uint16 {x:=spin(n);for n!=0{x=spin(x);n--};return x}
func fault(n,d uint16) uint16 {for n!=0{risky(n,d);n--};return n}
`)
	for _, name := range []string{"two", "before", "both"} {
		p := evalLoad(t, ".", ".", name)
		if !p.OwnFuel {
			t.Errorf("%s: the calls share fuel", name)
		}
		checkLoopBudget(t, p, 3, fields(2).Fields, 0)
	}
	p := evalLoad(t, ".", ".", "fault")
	if _, err := core.EvalFuel(p, fields(1, 0).Fields, 1); err != core.ErrFuel {
		t.Fatal(err)
	}
	if _, err := core.EvalFuel(p, fields(1, 0).Fields, 2); err != core.ErrDivideByZero {
		t.Fatal(err)
	}
}
