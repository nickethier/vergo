package core_test

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const wholeFixture = "../../testdata/conformance/m108_round"

// Compare compiled math.Floor, Ceil, Trunc and Round with fresh and restored IR
// and both Lean definitions, on halves, zeros, NaNs, numbers around 2^52 and
// 2^53 and 3,000 random ones. Go has two ways to compute the functions on amd64,
// and a third on 386. TestWholeNumbersMatchAssembly is about the Go source of
// package math instead, which these models do not use.
func TestWholeNumberOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	t.Setenv("GOAMD64", "v1")
	type row struct {
		Name string
		In   []uint64
		Out  uint64
	}
	least := map[string]int{
		"Floor": 3300, "Ceil": 3300, "Trunc": 3300, "Round": 3300, "Even": 3300,
		"Passed": 600, "Price": 600, "Steps": 600, "Narrow": 600, "Percent": 100, "Pages": 190,
	}
	checked := map[string]bool{}
	for _, target := range []struct {
		arch, debug string
		bits        int
	}{{"amd64", "", 64}, {"amd64", "cpu.sse41=off", 64}, {"386", "", 32}} {
		t.Run(strings.TrimSuffix(target.arch+"/"+target.debug, "/"), func(t *testing.T) {
			t.Setenv("GOARCH", target.arch)
			t.Setenv("GODEBUG", target.debug)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, wholeFixture, "TestNativeWholeNumbers")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("whole/%d ", target.bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range least {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, wholeFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) < count || p.Bits != target.bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					core.Obligations(p) // Describes every operation.
					width := 64
					if name == "Narrow" {
						width = 32
					}
					normal := func(n uint64) uint64 {
						if p.Results[0] == "int" {
							return n
						}
						return oneNaN(n, width)
					}
					var table []string
					for _, r := range rows[name] {
						var args []core.Value
						want := normal(r.Out)
						words := slices.Concat(r.In, []uint64{want})
						texts := make([]string, len(words))
						for i, n := range words {
							texts[i] = fmt.Sprint(n)
							if p.Results[0] == "int" {
								texts[i] = fmt.Sprint(int64(n))
							}
						}
						for _, n := range r.In {
							args = append(args, core.Value{Word: n})
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.Execute(p, args)
							if err != nil || got.Status != core.Returned || len(got.Results) != 1 || normal(got.Results[0].Word) != want {
								t.Fatalf("%s %v: got %+v %v, want %d", name, r.In, got, err, r.Out)
							}
						}
						table = append(table, "("+strings.Join(texts, ", ")+")")
					}
					probes := wholeProbes(p, table, width)
					// Most models differ only in this limit, which they do not use.
					key := strings.Replace(model, fmt.Sprintf("def indexLimit : Int := %d\n", uint64(1)<<(p.Bits-1)), "", 1) + probes
					if !checked[key] {
						checkOracleLean(t, model, probes)
						checked[key] = true
					}
				})
			}
		})
	}
}

// wholeProbes compares both Lean definitions with rows of one or two arguments
// and a result. A NaN can have any bits.
func wholeProbes(p *core.Program, rows []string, width int) string {
	typ, equal := fmt.Sprintf("BitVec %d", width), "same (%s) r"
	if p.Results[0] == "int" {
		typ, equal = "Int", "decide (%s = .done r)"
	}
	names := []string{"x", "y"}[:len(p.Inputs)]
	types := strings.Repeat(typ+" × ", len(names)) + typ
	var out strings.Builder
	fmt.Fprintf(&out, "\ndef same (x r : BitVec %d) : Bool := x == r || decide (Vergo.Float%[1]d.isNaN x ∧ Vergo.Float%[1]d.isNaN r)\n", width)
	for _, fn := range []string{"implementation", "interpreted"} {
		if fn == "interpreted" {
			rows = rows[:100] // Lean has proved that both forms agree.
		}
		for part := range slices.Chunk(rows, 100) {
			fmt.Fprintf(&out, "\nexample : ([%s] : List (%s)).all (fun (%s, r) => %s) = true := by decide +kernel\n",
				strings.Join(part, ", "), types, strings.Join(names, ", "), fmt.Sprintf(equal, fn+" "+strings.Join(names, " ")))
		}
	}
	return out.String()
}

func TestWholeNumberRejections(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	const bits = "bits of a floating-point number beside arithmetic, which does not say which NaN it returns"
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		for name, want := range map[string]string{
			"Bits": bits, "Negative": bits, "EvenHalf": bits,
			"Either":   "a function variable that depends on a branch or a loop",
			"Fraction": "unsupported callee: math.Modf",
		} {
			if _, err := core.Load(wholeFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
				t.Errorf("%s on %s: want %q, got %v", name, arch, want, err)
			}
		}
	}
}

// Only a function that Go writes in assembly needs the assumption about it, also
// when it is passed to another function.
func TestWholeNumberAssumption(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	t.Setenv("GOARCH", "amd64")
	for name, want := range map[string]bool{"Floor": true, "Pages": true, "Steps": true, "Narrow": true, "Passed": true, "Round": false, "Percent": false, "Price": false} {
		if _, got := core.ModelAssumptions([]*core.Program{evalLoad(t, wholeFixture, ".", name)})["float_whole"]; got != want {
			t.Errorf("%s: assumption %t, want %t", name, got, want)
		}
	}
}
