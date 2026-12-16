package core_test

import (
	"encoding/hex"
	"fmt"
	"os/exec"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const searchFixture = "../../testdata/conformance/m38_search"

func TestSearchCallbackOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestNative$", ".")
			cmd.Dir = searchFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			for i, name := range []string{"Named", "Method", "Capture"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, searchFixture, ".", name)
					if p.Bits != bits || p.InlinedLoop != "slices.IndexFunc" || len(p.TypeArgs) != 2 || len(p.Callees) != 1 {
						t.Fatalf("unexpected search specialization %+v", p)
					}
					restored, model := replayModel(t, p)
					_, receipt, err := core.RenderWithInterface(restored, "auto")
					if err != nil || receipt.InlinedLoop != p.InlinedLoop || !slices.Equal(receipt.TypeArgs, p.TypeArgs) {
						t.Fatalf("lost forwarded specialization: %+v %v", receipt, err)
					}
					var probes strings.Builder
					count := 0
					for line := range strings.SplitSeq(string(raw), "\n") {
						data, ok := strings.CutPrefix(line, fmt.Sprintf("search/%d ", bits))
						if !ok {
							continue
						}
						encoded, row, _ := strings.Cut(data, "/")
						bs, err := hex.DecodeString(encoded)
						if err != nil {
							t.Fatal(err)
						}
						var target uint64
						var answers [3]int
						if _, err = fmt.Sscan(row, &target, &answers[0], &answers[1], &answers[2]); err != nil {
							t.Fatal(err)
						}
						var xs []uint64
						for _, x := range bs {
							xs = append(xs, uint64(x))
						}
						args := []core.Value{{Slice: xs}}
						input := leanNatList(xs)
						if name != "Named" {
							args = append(args, core.Value{Word: target})
							input += fmt.Sprintf(" %d", target)
						}
						want := answers[i]
						visits := want + 1
						if want < 0 {
							visits = len(xs) + 1
						}
						for _, q := range []*core.Program{p, restored} {
							checkLoopBudget(t, q, visits, args, uint64(want))
						}
						oracleExample(&probes, fmt.Sprintf("%s %d", input, visits-1), ".exhausted")
						oracleExample(&probes, fmt.Sprintf("%s %d", input, visits), fmt.Sprintf(".done (%d)", want))
						count++
					}
					if count != 21 {
						t.Fatalf("observations %d", count)
					}
					if name == "Capture" {
						restored.Callees[0].Inputs = restored.Callees[0].Inputs[:1]
						if core.Validate(restored) == nil {
							t.Fatal("missing environment accepted")
						}
					}
					if checkOracleLean(t, model, probes.String()) && name == "Method" {
						bad := strings.Replace(model, "decide (x1 < x0)", "decide (x0 < x1)", 1)
						if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
							t.Fatalf("method receiver swap: %v %.900s", err, out)
						}
					}
				})
			}
		})
	}
}
