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

const conditionalFixture = "../../testdata/conformance/m12_conditional_mutation"

func TestConditionalReceiverOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativeConditional$", "-v", ".")
			cmd.Dir = conditionalFixture
			raw, err := cmd.CombinedOutput()
			if err != nil || !strings.Contains(string(raw), fmt.Sprintf("width %d\n", bits)) {
				t.Fatalf("%v: %s", err, raw)
			}
			for name, count := range map[string]int{"Stats.Accumulate": 12, "Counter.Adjust": 20} {
				t.Run(name, func(t *testing.T) { checkConditionalRows(t, name, string(raw), bits, count) })
			}
		})
	}
}

func checkConditionalRows(t *testing.T, name, raw string, bits, count int) {
	t.Helper()
	p := evalLoad(t, conditionalFixture, ".", name)
	if p.Bits != bits {
		t.Fatalf("wrong target width %d", p.Bits)
	}
	var probes strings.Builder
	observed := 0
	probe := func(args, want []core.Value, input, output string) {
		t.Helper()
		observed++
		if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("IR on %s: %+v, %v, want %s", input, got, err, output)
		}
		for _, fn := range []string{"implementation", "interpreted"} {
			fmt.Fprintf(&probes, "\nexample : %s %s = %s := by decide\n", fn, input, output)
		}
	}
	for line := range strings.SplitSeq(raw, "\n") {
		if data, ok := strings.CutPrefix(line, "accumulate "); ok && name == "Stats.Accumulate" {
			var a, b, c [3]int64
			if _, err := fmt.Sscan(data, &a[0], &a[1], &a[2], &b[0], &b[1], &b[2], &c[0], &c[1], &c[2]); err != nil {
				t.Fatal(err)
			}
			record := func(x [3]int64) core.Value { return fields(uint64(x[0]), uint64(x[1]), uint64(x[2])) }
			lit := func(x [3]int64) string { return fmt.Sprintf("⟨%d, %d, %d⟩", x[0], x[1], x[2]) }
			probe([]core.Value{record(a), record(b)}, []core.Value{record(c)}, lit(a)+" "+lit(b), lit(c))
		}
		if data, ok := strings.CutPrefix(line, "adjust "); ok && name == "Counter.Adjust" {
			var n, tag, flag, old, next, post, endTag uint64
			if _, err := fmt.Sscan(data, &n, &tag, &flag, &old, &next, &post, &endTag); err != nil {
				t.Fatal(err)
			}
			probe([]core.Value{fields(n, tag), {Word: flag}}, []core.Value{{Word: old}, {Word: next}, fields(post, endTag)},
				fmt.Sprintf("⟨%d, %d⟩ %t", n, tag, flag == 1), fmt.Sprintf("(%d, %d, ⟨%d, %d⟩)", old, next, post, endTag))
		}
	}
	if observed != count {
		t.Fatalf("got %d observations, want %d", observed, count)
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required for translation checks")
	}
	model, err := core.Render(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
		t.Fatalf("%v: %.1000s", err, out)
	}
	if name == "Counter.Adjust" {
		checkAdjustedResultSwap(t, model)
	}
}

func checkAdjustedResultSwap(t *testing.T, model string) {
	t.Helper()
	// Swap the two explicit results in the executable only.
	head, tail, ok := strings.Cut(model, "-- Agreement certificate")
	if !ok {
		t.Fatal("missing agreement")
	}
	start := strings.Index(head, "def implementation")
	if start < 0 {
		t.Fatal("missing implementation")
	}
	decl, body, ok := strings.Cut(head[start:], ":=\n")
	if !ok {
		t.Fatal("missing implementation body")
	}
	bad := head[:start] + decl + ":=\n  let (old, next, post) := (" + strings.TrimSpace(body) + ")\n  (next, old, post)\n-- Agreement certificate" + tail
	if _, out, err := check.Run(bad + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
		t.Fatalf("result swap should fail agreement: %v %.900s", err, out)
	}
}
