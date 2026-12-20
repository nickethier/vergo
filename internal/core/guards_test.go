package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

type loopObservation struct {
	Input, Post []uint64
	X, Result   int64
}

func loopObservations(t *testing.T, bits int) map[string][]loopObservation {
	t.Helper()
	raw := runNativeFixture(t, "testdata/guards", "TestNativeGuards")
	prefix := []byte(fmt.Sprintf("guards/%d: ", bits))
	for _, line := range bytes.Split(raw, []byte("\n")) {
		if data, ok := bytes.CutPrefix(line, prefix); ok {
			var rows map[string][]loopObservation
			if err := json.Unmarshal(data, &rows); err != nil {
				t.Fatal(err)
			}
			return rows
		}
	}
	t.Fatalf("missing native %d-bit observations: %.500s", bits, raw)
	return nil
}

// These native probes must survive a JSON round trip and both Lean
// translations, regardless of the loop's padded, optional or fuel ABI.
func TestRepresentationGuards(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := loopObservations(t, bits)
			for _, name := range []string{"E", "LenFirst", "LenFirstBool", "Divide", "W", "B", "AddLeft", "Product", "Quotient", "QuotientBool", "Shift"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, "testdata/guards", ".", name)
					restored, model := replayModel(t, p)
					for _, q := range []*core.Program{p, restored} {
						_, abi, err := core.RenderWithInterface(q, "auto")
						if err != nil || abi.Bits != bits || abi.MayReject || strings.Contains(strings.Join(abi.Guards, " "), "indexLimit") {
							t.Fatalf("guard metadata %+v %v", abi, err)
						}
						for _, guard := range abi.Guards {
							if !strings.Contains(model, guard) {
								t.Fatalf("absent guard %s", guard)
							}
						}
					}
					if len(rows[name]) != 4 {
						t.Fatalf("missing native observations for %s", name)
					}
					var probes strings.Builder
					for _, row := range rows[name] {
						row.check(t, p, restored, &probes)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func (row loopObservation) check(t *testing.T, p, restored *core.Program, probes *strings.Builder) {
	t.Helper()
	args := []core.Value{{Slice: row.Input}}
	input := fmt.Sprintf("%v [] 0", row.Input)
	result := fmt.Sprintf(".done (%d)", row.Result)
	if p.Writable {
		args = append(args, core.Value{Word: uint64(row.X)})
		input = fmt.Sprintf("%v (%d)", row.Input, row.X)
		result = fmt.Sprintf("some %v", row.Post)
	}
	if p.Inputs[len(p.Inputs)-1] == "bool" {
		args = append(args, core.Value{})
		if p.Writable {
			result = fmt.Sprintf(".done %v", row.Post)
		} else {
			input = fmt.Sprint(row.Input)
		}
		input += " false 3"
	}
	for _, q := range []*core.Program{p, restored} {
		o, err := core.ExecuteFuel(q, args, 3)
		if err != nil || o.Status != core.Returned {
			t.Fatalf("%s: %+v %v", input, o, err)
		}
		if p.Writable {
			if len(o.PostState) != 1 || !slices.Equal(o.PostState[0].Slice, row.Post) {
				t.Fatalf("%s: post-state %+v, want %v", input, o.PostState, row.Post)
			}
		} else if len(o.Results) != 1 || int64(o.Results[0].Word) != row.Result {
			t.Fatalf("%s: result %+v, want %d", input, o.Results, row.Result)
		}
	}
	oracleExample(probes, input, result)
}

// The same program can be checked against a named, bounded index contract
// without narrowing either the ordinary rendering or the evaluator.
func TestIndexContractGuards(t *testing.T) {
	p := evalLoad(t, ".", "slices", "Min")
	for _, kind := range []string{"min", "auto"} {
		t.Run(kind, func(t *testing.T) {
			model, abi, err := core.RenderWithInterface(p, kind)
			checked := kind == "min"
			if err != nil || abi.MayReject != checked || strings.Contains(strings.Join(abi.Guards, " "), "indexLimit") != checked {
				t.Fatalf("guard metadata %+v %v", abi, err)
			}
			var probes strings.Builder
			oracleExample(&probes, "[4, 3] [] 0", ".done 3")
			checkOracleLean(t, model, probes.String())
		})
	}
}

// A checked proof may exclude an overflowing operation. The same lifted
// program must still wrap in the evaluator and both automatic translations.
func TestIndexProjectionOverflow(t *testing.T) {
	enterProbeModule(t, `package probe
func Pair(xs []uint64, a,b int) (int,int) { return a-b, a/b }
`)
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", ".", "Pair")
			_, auto := replayModel(t, p)
			checked, abi, err := core.RenderWithInterface(p, "choose-pivot")
			if err != nil || !abi.MayReject {
				t.Fatalf("checked projection %+v %v", abi, err)
			}
			if again, err := core.Render(p, "auto"); err != nil || again != auto {
				t.Fatalf("checked projection changed automatic rendering: %v", err)
			}
			minInt := int64(-1) << (bits - 1)
			maxInt := ^minInt
			var ordinary, bounded strings.Builder
			for _, tc := range []struct {
				a, b, diff, quot int64
				rejectIndex      bool
			}{
				{5, 2, 3, 2, false},
				{maxInt, -1, minInt, -maxInt, true},
				// MinInt / -1 wraps even inside a checked projection.
				{minInt, -1, minInt + 1, minInt, false},
			} {
				input := fmt.Sprintf("[] (%d) (%d)", tc.a, tc.b)
				got, err := core.Eval(p, []core.Value{{}, {Word: uint64(tc.a)}, {Word: uint64(tc.b)}})
				if err != nil || len(got) != 2 || int64(got[0].Word) != tc.diff || int64(got[1].Word) != tc.quot {
					t.Fatalf("%s: got %v %v", input, got, err)
				}
				want := fmt.Sprintf("some (%d, %d)", tc.diff, tc.quot)
				oracleExample(&ordinary, input, want)
				if tc.rejectIndex {
					want = "none"
				}
				oracleExample(&bounded, input, want)
			}
			checkOracleLean(t, auto, ordinary.String())
			checkOracleLean(t, checked, bounded.String())
		})
	}
}
