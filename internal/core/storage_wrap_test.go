package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestStorageWrap(t *testing.T) {
	const dir = "testdata/guards"
	one := storageView{Data: []uint64{42}, Origin: 1}
	empty := storageView{Origin: 1}
	spare := storageView{Spare: []uint64{42}, Origin: 1}
	type probe struct {
		in  storageView
		out *storageView // nil for a bounds panic
	}
	identity := []probe{{one, &one}, {empty, &empty}}
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, dir, "TestNativeStorageWrap")
			for name, cases := range map[string][]probe{
				"Wrap": identity, "WrapReverse": identity,
				"WrapTwice": {{one, &spare}}, "WrapOpposite": {{one, &spare}},
				"WrapWindow": {{one, nil}}, "WrapAllocation": {{one, nil}},
			} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, dir, ".", name)
					restored, model := replayModel(t, p)
					var probes strings.Builder
					for _, q := range []*core.Program{p, restored} {
						_, abi, err := core.RenderWithInterface(q, "auto")
						if err != nil || abi.Bits != bits || !abi.MayReject || len(abi.Guards) != 1 || !strings.Contains(model, abi.Guards[0]) {
							t.Fatalf("expected only the consuming operation guard: %+v %v", abi, err)
						}
						probes.Reset() // replayModel checked the two Lean sources are identical.
						for _, tc := range cases {
							if tc.out != nil {
								row := storageRow{Name: name, In: []storageView{tc.in}, Out: *tc.out}
								row.check(t, q, &probes)
								continue
							}
							o, err := core.Execute(q, []core.Value{{Slice: tc.in.Data}})
							if err != nil || o.Status != core.Panicked || o.Cause != core.ErrBounds || o.Results != nil || o.PostState != nil {
								t.Fatalf("expected bounds panic: %+v %v", o, err)
							}
							oracleExample(&probes, "(fun _ _ => 0) "+tc.in.lean(), "none")
						}
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}
