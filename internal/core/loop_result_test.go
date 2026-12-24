package core_test

import (
	"errors"
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/looporacle"
)

// Compare compiled Go, the evaluator (which keeps separate frames) and the
// combined Lean model for callers that branch on the result of a loop. The
// model must need exactly as much fuel as the evaluator.
func TestLoopResultOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type input struct {
		values []core.Value
		lean   string
		visits int
		native func() uint64
	}
	const skipped = -1
	inputs := map[string][]input{}
	add := func(name, lean string, visits int, native func() uint64, values ...core.Value) {
		inputs[name] = append(inputs[name], input{values, lean, visits, native})
	}
	lists := [][]uint16{nil, {7}, {5, 6}, {4, 9, 4, 65535}}
	for _, xs := range lists {
		list, value := "[]", core.Value{}
		if len(xs) != 0 {
			list = strings.ReplaceAll(fmt.Sprint(xs), " ", ", ")
		}
		for _, x := range xs {
			value.Slice = append(value.Slice, uint64(x))
		}
		visits := func(x uint16) int {
			for i := range xs {
				if xs[i] == x {
					return i + 1
				}
			}
			return len(xs) + 1
		}
		first := 0
		for first < len(xs) && xs[first] <= 5 {
			first++
		}
		add("Above", list, first+1, func() uint64 { return uint64(looporacle.Above(xs)) }, value)
		for i := 0; i <= 4; i++ {
			v := skipped
			if i < len(xs) {
				v = visits(xs[i])
			}
			add("FirstAt", fmt.Sprintf("%s %d", list, i), v, func() uint64 { return bitWord(looporacle.FirstAt(xs, i)) }, value, core.Value{Word: uint64(i)})
		}
		for _, x := range []uint16{4, 6, 65535} {
			add("Follow", fmt.Sprintf("%s %d", list, x), visits(x), func() uint64 { return uint64(looporacle.Follow(xs, x)) }, value, core.Value{Word: uint64(x)})
		}
		for _, n := range []uint8{0, 2, 5, 6, 7, 8, 255} {
			v := min(int(n)+1, 7)
			if n > 200 || len(xs) == 0 {
				v = skipped
			}
			add("Decide", fmt.Sprintf("%s %d", list, n), v, func() uint64 { return uint64(looporacle.Decide(xs, n)) }, value, core.Value{Word: uint64(n)})
		}
	}
	for _, n := range []uint8{0, 1, 2, 3, 4, 200, 201} {
		v := min(int(n)+1, 7)
		if n == 3 || n > 200 {
			v = skipped
		}
		add("Either", fmt.Sprint(n), v, func() uint64 { return bitWord(looporacle.Either(n)) }, core.Value{Word: uint64(n)})
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		for name, inputs := range inputs {
			t.Run(arch+"/"+name, func(t *testing.T) {
				t.Setenv("GOARCH", arch)
				p := evalLoad(t, "./testdata/looporacle", ".", name)
				if p.Bits != bits {
					t.Fatalf("unexpected width %d", p.Bits)
				}
				restored, model := replayModel(t, p)
				var probes strings.Builder
				for _, in := range inputs {
					want, panics := native(in.native)
					fuel := max(in.visits, 0)
					result := fmt.Sprintf(".done %d", want)
					if p.Results[0] == "bool" {
						result = fmt.Sprintf(".done %t", want == 1)
					}
					if panics {
						result = ".panic"
					}
					for _, q := range []*core.Program{p, restored} {
						got, err := core.EvalFuel(q, in.values, fuel)
						if panics != errors.Is(err, core.ErrInvalid) || !panics && (err != nil || len(got) != 1 || got[0].Word != want) {
							t.Fatalf("%s: got %v, %v, want %s", in.lean, got, err, result)
						}
						if in.visits > 0 {
							if got, err := core.EvalFuel(q, in.values, fuel-1); !errors.Is(err, core.ErrFuel) {
								t.Fatalf("%s: got %v, %v with too little fuel", in.lean, got, err)
							}
						}
					}
					oracleExample(&probes, fmt.Sprintf("%s %d", in.lean, fuel), result)
					if in.visits > 0 {
						oracleExample(&probes, fmt.Sprintf("%s %d", in.lean, fuel-1), ".exhausted")
					}
				}
				checkOracleLean(t, model, probes.String())
			})
		}
	}
}

func native(f func() uint64) (result uint64, panics bool) {
	defer func() { panics = recover() != nil }()
	return f(), false
}

func TestLoopResultBoundary(t *testing.T) {
	enterProbeModule(t, `package probe
func spin(n uint16) uint16 {for n!=0{n--};return n}
func twice(n uint16) bool {return spin(n)==0||spin(n)==1}
func either(n uint16) uint16 {if n>5{return spin(n)};return spin(n+1)}
func unused(n uint16) bool {spin(n);return n==0}
`)
	for name, want := range map[string]uint64{"twice": 1, "either": 0, "unused": 0} {
		p := evalLoad(t, ".", ".", name)
		if !p.OwnFuel {
			t.Errorf("%s: the calls share fuel", name)
		}
		visits := 3
		if name == "either" {
			visits++
		}
		checkLoopBudget(t, p, visits, fields(2).Fields, want)
	}
}
