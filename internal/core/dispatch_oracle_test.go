package core_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const dispatchFixture = "../../testdata/conformance/m21_dispatch"

func TestDispatchOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-run", "^TestNativeDispatch$", "-count=1", "-v", ".")
			cmd.Dir = dispatchFixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			for name, count := range map[string]int{"First": 10, "Invoke": 2, "Size": 2} {
				p := evalLoad(t, dispatchFixture, ".", name)
				if p.Bits != bits {
					t.Fatalf("wrong width %d", p.Bits)
				}
				var probes strings.Builder
				for line := range bytes.SplitSeq(raw, []byte("\n")) {
					data, ok := bytes.CutPrefix(line, []byte("dispatch "))
					if !ok {
						continue
					}
					var r struct {
						Name   string
						X      []byte
						B      bool
						Result int
						Panic  bool
					}
					if err := json.Unmarshal(data, &r); err != nil {
						t.Fatal(err)
					}
					if r.Name != name {
						continue
					}
					count--
					args := []core.Value{{}}
					if r.B {
						args[0].Word = 1
					}
					input := fmt.Sprint(r.B)
					value := fmt.Sprint(r.Result)
					panicErr := core.ErrPanic
					if name == "First" {
						var xs []uint64
						for _, v := range r.X {
							xs = append(xs, uint64(v))
						}
						args = append([]core.Value{{Slice: xs}}, args...)
						input = leanNatList(xs) + " " + input
						value = fmt.Sprint(r.Result == 1)
						panicErr = core.ErrInvalid
					}
					got, err := core.Eval(p, args)
					result := ".done " + value
					if r.Panic {
						if !errors.Is(err, panicErr) || got != nil {
							t.Fatalf("%s %s: expected panic, got %v %v", name, input, got, err)
						}
						result = ".panic"
					} else if err != nil || len(got) != 1 || got[0].Word != uint64(r.Result) {
						t.Fatalf("%s %s: wanted %s, got %v %v", name, input, result, got, err)
					}
					for _, fn := range []string{"implementation", "interpreted"} {
						fmt.Fprintf(&probes, "\nexample : %s %s = %s := by decide\n", fn, input, result)
					}
				}
				if count != 0 {
					t.Fatalf("missing or duplicate %s rows: %d", name, count)
				}
				model, err := core.Render(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				if _, err := exec.LookPath("lean"); err == nil {
					if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
						t.Fatalf("%v: %.1500s", err, out)
					}
				}
				if name == "First" {
					if len(p.Callees) != 2 || p.Callees[0].Function == p.Callees[1].Function {
						t.Fatal("dynamic types collapsed")
					}
					p.Entry.Yes.Checks[0].ID = len(p.Callees)
					if core.Validate(p) == nil {
						t.Fatal("invalid dispatch target accepted")
					}
				}
			}
		})
	}
}
