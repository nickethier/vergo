package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const errorFixture = "../../testdata/conformance/m45_errors"

type errorRow struct {
	Name   string
	Args   []int64
	Slice  []uint64
	Value  int64
	Failed bool
}

// Compare native err != nil with the flag in fresh and restored IR, the
// executable Lean model and its quotation.
func TestErrorResults(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, errorFixture, "TestNativeErrors")
			rows := map[string][]errorRow{}
			for line := range strings.SplitSeq(string(raw), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("errors/%d ", bits)); ok {
					var r errorRow
					if err := json.Unmarshal([]byte(data), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, count := range map[string]int{"Divide": 6, "Window.Validate": 6, "Percent": 8, "Allowed": 8, "First": 8, "Nonzero": 8, "Drain": 6} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, errorFixture, ".", name)
					q, model := replayModel(t, p)
					if p.Bits != bits || len(rows[name]) != count || core.IsErrorFlag(p.Results[len(p.Results)-1]) == (name == "Allowed") {
						t.Fatalf("bits=%d results=%v observations=%d", p.Bits, p.Results, len(rows[name]))
					}
					if core.ModelAssumptions([]*core.Program{q})["error.nonNil"] == "" {
						t.Fatal("missing error assumption")
					}
					var probes strings.Builder
					seen := map[bool]bool{}
					for _, r := range rows[name] {
						seen[r.Failed] = true
						r.compare(t, &probes, p, q)
					}
					if !seen[true] || !seen[false] {
						t.Fatal("observations need both nil and non-nil errors")
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func (r errorRow) compare(t *testing.T, probes *strings.Builder, programs ...*core.Program) {
	t.Helper()
	var args []core.Value
	var words []uint64
	var input string
	for _, a := range r.Args {
		args = append(args, core.Value{Word: uint64(a)})
		words = append(words, uint64(a))
		input += fmt.Sprintf(" (%d)", a)
	}
	flag := core.Value{Word: bitWord(r.Failed)}
	want := []core.Value{{Word: uint64(r.Value)}, flag}
	output := fmt.Sprintf("(%d,%t)", r.Value, r.Failed)
	fuel := 0
	switch r.Name {
	case "Divide":
		output = ".done " + output
	case "Allowed":
		want, output = want[1:], fmt.Sprint(r.Failed)
	case "Window.Validate":
		args = []core.Value{fields(words...)}
		input = fmt.Sprintf(" ⟨%d,%d⟩", r.Args[0], r.Args[1])
		want, output = want[1:], fmt.Sprint(r.Failed)
	case "First":
		args = []core.Value{{Slice: r.Slice}}
		input, output = " "+leanNatList(r.Slice), "some "+output
	case "Nonzero":
		args = []core.Value{{Slice: r.Slice}}
		fuel = len(r.Slice) + 1
		if i := slices.Index(r.Slice, 0); i >= 0 {
			fuel = i + 1
		}
		want = want[1:]
		input, output = " "+leanNatList(r.Slice), fmt.Sprintf(".done %t", r.Failed)
	case "Drain":
		fuel = int(r.Args[0]-r.Value) + 1
		output = fmt.Sprintf(".done %d %t", r.Value, r.Failed)
	}
	for _, p := range programs {
		if fuel == 0 {
			if got, err := core.Eval(p, args); err != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%s%s: got %+v %v, want %+v", r.Name, input, got, err, want)
			}
			continue
		}
		if got, err := core.ExecuteFuel(p, args, fuel-1); err != nil || got.Status != core.Exhausted {
			t.Fatalf("%s%s: premature result %+v %v", r.Name, input, got, err)
		}
		got, err := core.ExecuteFuel(p, args, fuel)
		if err != nil || got.Status != core.Returned || !reflect.DeepEqual(got.Results, want) {
			t.Fatalf("%s%s: got %+v %v, want %+v", r.Name, input, got, err, want)
		}
	}
	if fuel > 0 {
		oracleExample(probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
		input += fmt.Sprint(" ", fuel)
	}
	oracleExample(probes, input, output)
}

// Error flags remain results. A forged IR cannot admit one as an input, a
// loop slot or the operand of a comparison between two errors.
func TestErrorFlagBoundary(t *testing.T) {
	load := func(name string) *core.Program { return evalLoad(t, errorFixture, ".", name) }
	for name, bad := range map[string]func() *core.Program{
		"input": func() *core.Program { p := load("Divide"); p.Inputs[0] = "error.nonNil"; return p },
		"slot":  func() *core.Program { p := load("Drain"); p.Slots[0] = "error.nonNil"; return p },
		"comparison": func() *core.Program {
			p := load("Percent")
			c := p.Entry.Cond
			c.Args = []*core.Expr{c.Args[0], c.Args[0]}
			return p
		},
	} {
		if err := core.Validate(bad()); err == nil {
			t.Errorf("accepted error flag as %s", name)
		}
	}
}
