package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const interfaceFixture = "../../testdata/conformance/m40_interfaces"

func TestInterfaceValues(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, interfaceFixture, "TestNative")
			for i, name := range []string{"Dispatch", "Switch", "Assert", "Equal", "Alias"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, interfaceFixture, ".", name)
					if p.Bits != bits {
						t.Fatalf("width %d", p.Bits)
					}
					restored, model := replayModel(t, p)
					var probes strings.Builder
					count := 0
					for line := range strings.SplitSeq(string(raw), "\n") {
						row, ok := strings.CutPrefix(line, fmt.Sprintf("interfaces/%d ", bits))
						if !ok {
							continue
						}
						var n, m uint64
						var b, ptr, equal, alias bool
						var answers [5]uint64
						if _, err := fmt.Sscan(row, &n, &m, &b, &ptr, &answers[0], &answers[1], &answers[2], &equal, &alias); err != nil {
							t.Fatal(err)
						}
						answers[3], answers[4] = bitWord(equal), bitWord(alias)
						args := []core.Value{{Word: n}}
						input := fmt.Sprint(n)
						switch name {
						case "Switch":
							args = append(args, core.Value{Word: bitWord(b)})
							input += fmt.Sprintf(" %t", b)
						case "Equal":
							args = append(args, core.Value{Word: m})
							input += fmt.Sprintf(" %d", m)
						}
						args = append(args, core.Value{Word: bitWord(ptr)})
						input += fmt.Sprintf(" %t", ptr)
						want := answers[i]
						for _, q := range []*core.Program{p, restored} {
							got, err := core.Eval(q, args)
							if err != nil || len(got) != 1 || got[0].Word != want {
								t.Fatalf("%s expected %d got %v %v", input, want, got, err)
							}
						}
						out := fmt.Sprint(want)
						if p.Results[0] == "bool" {
							out = fmt.Sprint(want == 1)
						}
						oracleExample(&probes, input, out)
						count++
					}
					if count != 20 {
						t.Fatalf("observations %d", count)
					}
					if name == "Dispatch" {
						if len(restored.Callees) != 2 || restored.Callees[0].Function == restored.Callees[1].Function {
							t.Fatal("lost dispatch targets")
						}
						restored.Entry.Yes.Checks[0].ID = 1
						if core.Validate(restored) == nil {
							t.Fatal("accepted receiver with the wrong record identity")
						}
					}
					if checkOracleLean(t, model, probes.String()) && name == "Dispatch" {
						bad := strings.Replace(model, "x0.«f_N» + 1", "x0.«f_N» + 2", 1)
						if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
							t.Fatalf("pointer renderer mutation: %v %.1000s", err, out)
						}
					}
				})
			}
		})
	}
}
