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

// Compare compiled loops that keep, take and return strings with their models.
func TestScanning(t *testing.T) {
	checkTexts(t, scanningFixture, "scanning", "TestNativeScanning", map[string]int{
		"Trim": 16, "Cut": 16, "Digits": 16, "Double": 16, "Last": 48, "Chunks": 80, "Ascending": 80, "Shared": 64,
	})
}

// checkTexts compares compiled functions on strings and scalars with fresh and
// restored IR and both Lean definitions. Loops also run with one unit of fuel
// too few. The counts are the native observations of each function.
func checkTexts(t *testing.T, fixture, label, test string, counts map[string]int) {
	t.Helper()
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	type row struct {
		Name    string
		In, Out []string
		Panic   bool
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
		if text, ok := strings.CutPrefix(s, "["); ok {
			v, items := core.Value{Slice: []uint64{}}, []string{}
			for _, item := range strings.Fields(strings.TrimSuffix(text, "]")) {
				n, err := strconv.Atoi(item)
				if err != nil {
					t.Fatal(err)
				}
				v.Slice = append(v.Slice, uint64(n))
				items = append(items, item)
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
			for line := range strings.SplitSeq(string(runNativeFixture(t, fixture, test)), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("%s/%d ", label, bits)); ok {
					var r row
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range counts {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					q, model := replayModel(t, p)
					if len(rows[name]) != count || p.Bits != bits || p.Function != name {
						t.Fatalf("%s: %d bits, %d observations", p.Function, p.Bits, len(rows[name]))
					}
					var probes strings.Builder
					// The last definitions belong to the function itself.
					signature := model[strings.LastIndex(model, "\ndef implementation "):]
					signature, _, _ = strings.Cut(signature, ":=")
					loops, stops := strings.Contains(signature, "fuel"), strings.Contains(signature, "Outcome")
					for _, r := range rows[name] {
						args, input := cells(r.In)
						want, results := cells(r.Out)
						status, output := core.Returned, "(.done"+results+")"
						if !loops {
							output = "(" + strings.ReplaceAll(strings.TrimSpace(results), " ", ", ") + ")"
							if stops {
								output = "(.done " + output + ")"
							}
						}
						if r.Panic {
							status, output = core.Panicked, ".panic"
						}
						// No probe visits its header more often than this.
						fuel := 0
						for ; fuel < 25; fuel++ {
							if got, err := core.ExecuteFuel(p, args, fuel); err != nil || got.Status != core.Exhausted {
								break
							}
						}
						if !loops && fuel > 0 {
							t.Fatalf("%s%s needs %d units of fuel", name, input, fuel)
						}
						for _, p := range []*core.Program{p, q} {
							got, err := core.ExecuteFuel(p, args, fuel)
							if err != nil || got.Status != status || !same(got.Results, want) {
								t.Fatalf("%s%s: got %+v %v, want %+v", name, input, got, err, r)
							}
						}
						if loops {
							// A function that returns before its loop needs no fuel.
							if fuel > 0 {
								oracleExample(&probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
							}
							input = fmt.Sprintf("%s %d", input, fuel)
						}
						oracleExample(&probes, input, output)
					}
					// A long table takes Lean many steps to look up.
					checkOracleLean(t, model, "set_option maxRecDepth 4096\n"+probes.String())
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
