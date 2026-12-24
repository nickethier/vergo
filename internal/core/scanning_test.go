package core_test

import (
	"encoding/hex"
	"encoding/json"
	"fmt"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const scanningFixture = "../../testdata/conformance/m58_scanning"

// Compare compiled loops that keep, take and return strings with fresh and
// restored IR and both Lean definitions, also with one unit of fuel too few.
func TestScanning(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []string
		Panic   bool
	}
	counts := map[string]int{
		"Trim": 16, "Cut": 16, "Digits": 16, "Double": 16, "Last": 48, "Chunks": 80, "Ascending": 80, "Shared": 64,
	}
	// cell returns the evaluator's and Lean's form of a native value.
	cell := func(s string) (core.Value, string) {
		if text, ok := strings.CutPrefix(s, "s"); ok {
			data, err := hex.DecodeString(text)
			if err != nil {
				t.Fatal(err)
			}
			v, items := core.Value{Slice: []uint64{}}, []string{}
			for _, b := range data {
				v.Slice = append(v.Slice, uint64(b))
				items = append(items, fmt.Sprint(b))
			}
			return v, "[" + strings.Join(items, ",") + "]"
		}
		if s == "true" || s == "false" {
			return core.Value{Word: bitWord(s == "true")}, s
		}
		n, err := strconv.Atoi(s)
		if err != nil {
			t.Fatal(err)
		}
		return core.Value{Word: uint64(n)}, "(" + s + ")"
	}
	cells := func(words []string) (values []core.Value, lean string) {
		for _, w := range words {
			v, text := cell(w)
			values, lean = append(values, v), lean+" "+text
		}
		return values, lean
	}
	same := func(got, want []core.Value) bool {
		if len(got) != len(want) {
			return false
		}
		for i := range got {
			if got[i].Word != want[i].Word || len(got[i].Slice) != len(want[i].Slice) ||
				len(want[i].Slice) != 0 && !reflect.DeepEqual(got[i].Slice, want[i].Slice) {
				return false
			}
		}
		return true
	}
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]row{}
			for line := range strings.SplitSeq(string(runNativeFixture(t, scanningFixture, "TestNativeScanning")), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("scanning/%d ", bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range counts {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, scanningFixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						args, input := cells(r.In)
						want, results := cells(r.Out)
						status, output := core.Returned, "(.done"+results+")"
						if r.Panic {
							status, output = core.Panicked, ".panic"
						}
						// No probe visits its header more often than this.
						fuel := 0
						for ; fuel < 20; fuel++ {
							if got, err := core.ExecuteFuel(p, args, fuel); err != nil || got.Status != core.Exhausted {
								break
							}
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.ExecuteFuel(p, args, fuel)
							if err != nil || got.Status != status || !same(got.Results, want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						if fuel > 0 {
							oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
						}
						oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel), output)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

// A slice expression with a length of zero makes no progress.
func TestScanningExhausted(t *testing.T) {
	p := evalLoad(t, scanningFixture, ".", "Chunks")
	args := []core.Value{{Slice: []uint64{1}}, {}}
	if got, err := core.ExecuteFuel(p, args, 1000); err != nil || got.Status != core.Exhausted {
		t.Fatalf("got %+v %v", got, err)
	}
}
