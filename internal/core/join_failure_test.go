package core_test

import (
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// A discarded division is one fault site, regardless of which incoming
// edge provides the numerator. Its identity must survive serialization.
func TestSharedFaultSite(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, "testdata/joins", ".", "JoinFault")
			restored, model := replayModel(t, p)
			var probes strings.Builder
			var id string
			for _, x := range []uint64{0, 3} {
				for _, q := range []*core.Program{p, restored} {
					r, err := core.Observe(q, []core.Value{{Word: x}, {}}, nil)
					if err != nil || r.Status != core.Panicked || r.Cause != core.ErrDivideByZero || len(r.Trace) != 1 || !strings.HasPrefix(r.Trace[0].Block, "block.") || r.Trace[0].Operation != "/" {
						t.Fatalf("x=%d: %+v site=%+v err=%v", x, r, r.Trace, err)
					}
					key := fmt.Sprintf("%s.arithmetic.%d", r.Trace[0].Block, r.Trace[0].Index)
					if id == "" {
						id = key
					}
					if id != key || !slices.ContainsFunc(core.Obligations(q), func(o core.Obligation) bool { return o.ID == key }) {
						t.Fatalf("want shared obligation %s, got %s", id, key)
					}
				}
				oracleExample(&probes, fmt.Sprintf("%d 0", x), ".panic")
			}
			checkOracleLean(t, model, probes.String())
		})
	}
}
