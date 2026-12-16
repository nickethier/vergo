package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const compositionFixture = "../../testdata/conformance/m24_composition"

type compositionRow struct {
	Name            string
	A, B            uint64
	Key, Enabled    bool
	Before, After   [2][]uint64
	N, Seed, Result uint64
	Bytes           []uint64
	Panic           bool
}

type compositionCase struct {
	count  int
	helper string
}

func TestCompositionOracle(t *testing.T) {
	compositionOracle(t, compositionFixture, map[string]compositionCase{
		"Tick": {40, "Advance"}, "Update": {10, "Advance"}, "Repeat": {8, "Advance"}, "Score": {12, "Advance"},
	})
}

func TestReaderOracle(t *testing.T) {
	compositionOracle(t, "../../testdata/conformance/m27_readers", map[string]compositionCase{
		"Inspect": {20, "lookup"}, "Observe": {10, "read"}, "Sized": {4, "size"},
	})
}

func compositionOracle(t *testing.T, fixture string, cases map[string]compositionCase) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-v", "-count=1", "-run", "^TestNativeComposition$", ".")
			cmd.Dir = fixture
			raw, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, raw)
			}
			rows := map[string][]compositionRow{}
			for line := range strings.SplitSeq(string(raw), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("composition/%d ", bits)); ok {
					var r compositionRow
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, target := range cases {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, fixture, ".", name)
					if p.Bits != bits || len(rows[name]) != target.count || len(p.Callees) != 1 || p.Callees[0].Function != target.helper {
						t.Fatalf("bits=%d observations=%d callees=%d", p.Bits, len(rows[name]), len(p.Callees))
					}
					data, err := json.Marshal(p)
					if err != nil {
						t.Fatal(err)
					}
					var restored core.Program
					if err := json.Unmarshal(data, &restored); err != nil {
						t.Fatal(err)
					}
					model, err := core.Render(&restored, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if original, err := core.Render(p, "auto"); err != nil || model != original {
						t.Fatalf("render changed after JSON replay: %v", err)
					}
					var probes strings.Builder
					for _, r := range rows[name] {
						r.compare(t, &probes, p, &restored)
					}
					if _, err := exec.LookPath("lean"); err != nil {
						return
					}
					if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
						t.Fatalf("%v %.1400s", err, out)
					}
					if name == "Repeat" || name == "Observe" {
						rejectLostHelper(t, model)
					}
				})
			}
		})
	}
}

func (r compositionRow) compare(t *testing.T, probes *strings.Builder, programs ...*core.Program) {
	t.Helper()
	example := func(input, output string) {
		for _, f := range []string{"implementation", "interpreted"} {
			fmt.Fprintf(probes, "\nexample : %s %s = %s := by decide\n", f, input, output)
		}
	}
	if r.Name == "Score" || r.Name == "Sized" {
		args := []core.Value{{Slice: r.Bytes}, {Word: r.Seed}}
		visits := 3
		if r.Panic {
			visits = len(r.Bytes) + 1
		}
		input := fmt.Sprintf("%s %d ", leanNatList(r.Bytes), r.Seed)
		example(input+fmt.Sprint(visits-1), ".exhausted")
		want := core.Outcome{Status: core.Returned, Results: []core.Value{{Word: r.Result}}}
		output := fmt.Sprintf(".done %d", r.Result)
		if r.Panic {
			want = core.Outcome{Status: core.Panicked, Cause: core.ErrBounds}
			output = ".panic"
		}
		for _, p := range programs {
			if got, err := core.ExecuteFuel(p, args, visits-1); err != nil || got.Status != core.Exhausted {
				t.Fatalf("%s: premature result %+v %v", input, got, err)
			}
			if got, err := core.ExecuteFuel(p, args, visits); err != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%s: got %+v %v want %+v", input, got, err, want)
			}
		}
		example(input+fmt.Sprint(visits), output)
		return
	}
	if r.Name == "Repeat" {
		args := fields(r.N, r.Seed).Fields
		for _, p := range programs {
			checkLoopBudget(t, p, int(r.N)+1, args, r.Result)
		}
		example(fmt.Sprintf("%d %d %d", r.N, r.Seed, r.N), ".exhausted")
		example(fmt.Sprintf("%d %d %d", r.N, r.Seed, r.N+1), fmt.Sprintf(".done %d", r.Result))
		return
	}
	snapshot := func(s []uint64) string {
		if r.Name == "Update" || r.Name == "Observe" {
			return fmt.Sprintf("⟨%d⟩", s[0])
		}
		return fmt.Sprintf("⟨%t,%d,%t,%d⟩", s[0] != 0, s[1], s[2] != 0, s[3])
	}
	args := []core.Value{{Word: r.A}, {Word: r.B}, fields(r.Before[0]...), fields(r.Before[1]...)}
	input := fmt.Sprintf("%d %d %s %s", r.A, r.B, snapshot(r.Before[0]), snapshot(r.Before[1]))
	if r.Name == "Tick" || r.Name == "Inspect" {
		args = append(args, core.Value{Word: bitWord(r.Key)})
		input += fmt.Sprintf(" %t", r.Key)
	}
	args = append(args, core.Value{Word: bitWord(r.Enabled)})
	input += fmt.Sprintf(" %t", r.Enabled)
	want := core.Outcome{Status: core.Returned, Results: []core.Value{{Word: r.Result}}, PostState: []core.Value{fields(r.After[0]...), fields(r.After[1]...)}}
	output := fmt.Sprintf("(%d,%s,%s)", r.Result, snapshot(r.After[0]), snapshot(r.After[1]))
	if r.Panic {
		want = core.Outcome{Status: core.Panicked, Cause: core.ErrPanic}
		output = ".panic"
	} else if r.Name == "Tick" || r.Name == "Inspect" {
		output = ".done " + output
	}
	for _, p := range programs {
		if got, err := core.Execute(p, args); err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%s: got %+v %v want %+v", input, got, err, want)
		}
	}
	example(input, output)
}

// Change the executable helper alone. Its independently quoted SSA must
// still compute the original value, so the agreement proof must fail.
func rejectLostHelper(t *testing.T, model string) {
	t.Helper()
	before, decl, ok := strings.Cut(model, "def implementation ")
	sig, body, found := strings.Cut(decl, ":=\n")
	_, rest, end := strings.Cut(body, "\n")
	if !ok || !found || !end || !strings.Contains(before, "namespace Callee0") {
		t.Fatal("missing helper implementation")
	}
	bad := before + "def implementation " + sig + ":=\n  0\n" + rest
	if _, out, err := check.Run(bad + pageOracleAudit); err == nil || (!strings.Contains(out, "tactic 'rfl' failed") && !strings.Contains(out, "unsolved goals")) {
		t.Fatalf("changed helper should fail agreement: %v %.1200s", err, out)
	}
}
