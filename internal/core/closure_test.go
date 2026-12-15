package core_test

import (
	"errors"
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const closureFixture = "../../testdata/conformance/m20_closures"

func TestClosureOracle(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestNativeClosure$", ".")
			cmd.Dir = closureFixture
			raw, err := cmd.CombinedOutput()
			if err != nil || !strings.Contains(string(raw), fmt.Sprintf("width %d\n", bits)) {
				t.Fatalf("%v %s", err, raw)
			}
			p := evalLoad(t, closureFixture, ".", "Sort3")
			named := evalLoad(t, closureFixture, ".", "Ascending3")
			if p.Bits != bits {
				t.Fatal(p.Bits)
			}
			var probes strings.Builder
			count := 0
			for line := range strings.SplitSeq(string(raw), "\n") {
				data, ok := strings.CutPrefix(line, "sort ")
				if !ok {
					continue
				}
				var a, b, c, d, x, y, z uint64
				if _, err := fmt.Sscan(data, &a, &b, &c, &d, &x, &y, &z); err != nil {
					t.Fatal(err)
				}
				args := []core.Value{{Word: a}, {Word: b}, {Word: c}, {Word: d}}
				want := []core.Value{{Word: x}, {Word: y}, {Word: z}}
				if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
					t.Fatalf("%s: %v %v", data, got, err)
				}
				if d == 0 {
					if got, err := core.Eval(named, args[:3]); err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("named %s: %v %v", data, got, err)
					}
				}
				for _, fn := range []string{"implementation", "interpreted"} {
					fmt.Fprintf(&probes, "\n#guard %s %d %d %d %t == (%d,%d,%d)\n", fn, a, b, c, d == 1, x, y, z)
				}
				count++
			}
			if count != 18 {
				t.Fatal(count)
			}
			model, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			// Dropping the environment from a specialized call must invalidate the IR.
			call := p.Entry.Checks[0]
			call.Args = call.Args[:3]
			if core.Validate(p) == nil {
				t.Fatal("missing capture accepted")
			}
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
				t.Fatalf("%v %.900s", err, out)
			}
			// Corrupt just the executable capture read. Preserve the quoted program.
			bad := strings.Replace(model, "if c then", "if (!c) then", 1)
			if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
				t.Fatalf("capture reversal should break agreement: %v %.900s", err, out)
			}
		})
	}
}

func TestClosureFault(t *testing.T) {
	p := evalLoad(t, closureFixture, ".", "Divide")
	if _, err := core.Eval(p, []core.Value{{Word: 8}, {}}); !errors.Is(err, core.ErrDivideByZero) {
		t.Fatal(err)
	}
	if got, err := core.Eval(p, []core.Value{{Word: 8}, {Word: 2}}); err != nil || got[0].Word != 4 {
		t.Fatal(got, err)
	}
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.MayPanic {
		t.Fatal(abi, err)
	}
}

func TestClosureSpecializations(t *testing.T) {
	p := evalLoad(t, closureFixture, ".", "Both")
	got, err := core.Eval(p, []core.Value{{Word: 7}, {Word: 8}, {Word: 10}})
	if err != nil || !reflect.DeepEqual(got, []core.Value{{Word: 5}, {Word: 11}}) {
		t.Fatal(got, err)
	}
}
