package core_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/cuts"
)

func TestInstalledCuts(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			native := string(runNativeFixture(t, "./testdata/cuts", "TestCuts"))
			for name, cut := range map[string]func(string, string) (string, bool){"CutPrefix": strings.CutPrefix, "CutSuffix": strings.CutSuffix} {
				p := evalLoad(t, ".", "strings", name)
				q, model := replayModel(t, p)
				var probes strings.Builder
				for _, tc := range cuts.Cases {
					s, affix := tc[0], tc[1]
					rest, found := cut(s, affix)
					row := fmt.Sprintf("%s %q %q %q %t\n", name, s, affix, rest, found)
					if !strings.Contains(native, "\n"+row) {
						t.Fatalf("missing native row %s", row)
					}
					args := []core.Value{stringValue(s), stringValue(affix)}
					want := stringValue(rest)
					for _, program := range []*core.Program{p, q} {
						out, err := core.Eval(program, args)
						if err != nil || len(out) != 2 || !slices.Equal(out[0].Slice, want.Slice) || out[1].Word != bitWord(found) {
							t.Fatalf("%s(%q,%q): %v %v, want %q %t", name, s, affix, out, err, rest, found)
						}
					}
					oracleExample(&probes, leanNatList(args[0].Slice)+" "+leanNatList(args[1].Slice), fmt.Sprintf(".done (%s, %t)", leanNatList(want.Slice), found))
				}
				checkOracleLean(t, model, probes.String())
			}
		})
	}
}
