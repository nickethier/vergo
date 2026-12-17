package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// These are characterization tests. The legacy adapters can lose a valid
// result even when Lean agreement passes. Keep the native expectations when
// retiring these guards and change the corresponding observations to match.
func TestRepresentationGuards(t *testing.T) {
	const dir = "testdata/guards"
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, dir, "TestNativeGuards")
			maxInt := uint64(1)<<(bits-1) - 1
			minInt := ^maxInt
			for _, tc := range []struct {
				name, input, result, guard string
				args                       []core.Value
				status                     core.ExecutionStatus
			}{
				{"E", "[9] [] 0", ".invalid", "indexLimit", []core.Value{{Slice: []uint64{9}}}, core.Returned},
				{"W", fmt.Sprintf("[9] %d", maxInt), "none", "indexLimit", []core.Value{{Slice: []uint64{9}}, {Word: maxInt}}, core.Rejected},
				{"B", fmt.Sprintf("[9] %d false 3", maxInt), fmt.Sprintf(".done [%d]", minInt), "", []core.Value{{Slice: []uint64{9}}, {Word: maxInt}, {}}, core.Returned},
				{"Wrap", "(fun _ _ => 0) ⟨[42], [], 1, 0⟩", "none", "storageLimit", []core.Value{{Slice: []uint64{42}}}, core.Rejected},
			} {
				t.Run(tc.name, func(t *testing.T) {
					p := evalLoad(t, dir, ".", tc.name)
					restored, model := replayModel(t, p)
					for _, q := range []*core.Program{p, restored} {
						_, abi, err := core.RenderWithInterface(q, "auto")
						wantGuard := tc.guard != ""
						if err != nil || abi.Bits != bits || abi.MayReject != wantGuard ||
							(len(abi.Guards) > 0) != wantGuard || !strings.Contains(strings.Join(abi.Guards, " "), tc.guard) {
							t.Fatalf("guard metadata %+v %v", abi, err)
						}
						for _, guard := range abi.Guards {
							if !strings.Contains(model, guard) {
								t.Fatalf("absent guard %s", guard)
							}
						}
						o, err := core.ExecuteFuel(q, tc.args, 3)
						if err != nil || o.Status != tc.status {
							t.Fatalf("outcome %+v %v", o, err)
						}
						if tc.status == core.Rejected {
							if o.Cause != core.ErrRepresentation || o.PostState != nil || o.Results != nil {
								t.Fatalf("unexpected rejection %+v", o)
							}
							if _, err := core.EvalFuel(q, tc.args, 3); err != core.ErrInvalid {
								t.Fatalf("legacy error %v", err)
							}
						} else if (tc.name == "E" && o.Results[0].Word != minInt) || (tc.name == "B" && o.PostState[0].Slice[0] != minInt) {
							t.Fatalf("unexpected return %+v", o)
						}
					}
					var probes strings.Builder
					oracleExample(&probes, tc.input, tc.result)
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}
