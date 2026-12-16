package core_test

import (
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const meterDir = "../../testdata/conformance/m31_records"

func TestMeterReceiver(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestNativeMeter$", ".")
			cmd.Dir = meterDir
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			p := evalLoad(t, meterDir, ".", "Meter.Tick")
			replay, model := replayModel(t, p)
			meter := func(n, b, l, id uint64) core.Value {
				counters := core.Value{Fields: []core.Value{fields(n, b), {Word: l}}}
				return core.Value{Fields: []core.Value{counters, {Word: id}}}
			}
			var probes strings.Builder
			count := 0
			for line := range strings.SplitSeq(string(raw), "\n") {
				row, ok := strings.CutPrefix(line, fmt.Sprintf("meter/%d ", bits))
				if !ok {
					continue
				}
				var n, old, next, backup, label, id uint64
				var enabled bool
				if _, err := fmt.Sscan(row, &n, &enabled, &old, &next, &backup, &label, &id); err != nil {
					t.Fatal(err)
				}
				for _, q := range []*core.Program{p, replay} {
					want := []core.Value{{Word: old}, meter(next, backup, label, id)}
					got, err := core.Eval(q, []core.Value{meter(n, 11, 13, 17), {Word: bitWord(enabled)}})
					if err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("%s got %v %v", line, got, err)
					}
				}
				oracleExample(&probes, fmt.Sprintf("⟨⟨⟨%d,11⟩,13⟩,17⟩ %t", n, enabled), fmt.Sprintf("(%d,⟨⟨⟨%d,%d⟩,%d⟩,%d⟩)", old, next, backup, label, id))
				count++
			}
			if count != 8 || p.Bits != bits {
				t.Fatalf("%d observations at %d bits", count, p.Bits)
			}
			if checkOracleLean(t, model, probes.String()) {
				// Swap two fields of identical type in the executable result only.
				bad := strings.Replace(model, ".«f_Backup»", ".«f_Count»", 1)
				if _, out, err := check.Run(bad); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
					t.Fatalf("mutation: %v %.1000s", err, out)
				}
			}
			for _, path := range [][]int{{0, 1}, {0, 2}, {1, 0}, {0, -1}, nil} {
				replay.Entry.Yes.ReceiverStores[0].Path = path
				if err := core.Validate(replay); err == nil {
					t.Fatalf("accepted corrupt field path %v", path)
				}
			}
		})
	}
}
