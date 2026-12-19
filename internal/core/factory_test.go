package core_test

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const factoryFixture = "../../testdata/conformance/m39_closures"

func TestFactoryOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, factoryFixture, "TestNative")
			for _, name := range []string{"Observe", "Adjust"} {
				t.Run(name, func(t *testing.T) { checkFactory(t, raw, name, bits) })
			}
		})
	}
}

func checkFactory(t *testing.T, raw []byte, name string, bits int) {
	p := evalLoad(t, factoryFixture, ".", name)
	if p.Bits != bits {
		t.Fatal(p.Bits)
	}
	restored, model := replayModel(t, p)
	var probes strings.Builder
	count := 0
	for line := range strings.SplitSeq(string(raw), "\n") {
		data, ok := strings.CutPrefix(line, fmt.Sprintf("%s/%d ", strings.ToLower(name), bits))
		if !ok {
			continue
		}
		var a, b, step, x, y, z uint64
		if _, err := fmt.Sscan(data, &a, &b, &step, &x, &y, &z); err != nil {
			t.Fatal(err)
		}
		args := []core.Value{{Word: a}, {Word: b}, {Word: step}}
		want := []core.Value{{Word: x}, {Word: y}, {Word: z}}
		for _, q := range []*core.Program{p, restored} {
			if got, err := core.Eval(q, args); err != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%s: %v %v", data, got, err)
			}
		}
		oracleExample(&probes, fmt.Sprintf("%d %d %d", a, b, step), fmt.Sprintf("(%d,%d,%d)", x, y, z))
		count++
	}
	if count != 27 {
		t.Fatal(count)
	}
	if checkOracleLean(t, model, probes.String()) {
		bad := strings.Replace(model, "x + c", "y + c", 1)
		if bad == model {
			t.Fatal("missing executable cell read")
		}
		if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
			t.Fatalf("cell substitution: %v %.900s", err, out)
		}
	}
}
