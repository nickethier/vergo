package core_test

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const frameFixture = "./testdata/frames"

type frameObservation struct {
	Name       string
	Args, Want []uint64
	Visits     int
	Panic      bool
}

func TestCallFrames(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			rows := map[string][]frameObservation{}
			raw := runNativeFixture(t, frameFixture, "TestNativeFrames")
			for line := range strings.SplitSeq(string(raw), "\n") {
				if data, ok := strings.CutPrefix(line, fmt.Sprintf("frame/%d ", bits)); ok {
					var row frameObservation
					if err := json.Unmarshal([]byte(data), &row); err != nil {
						t.Fatal(err)
					}
					rows[row.Name] = append(rows[row.Name], row)
				}
			}
			for _, name := range []string{
				"Inline", "Direct", "Callback", "Forward[uint8]", "Mixed",
				"Iterative", "Recursive", "Wrapped", "Compared", "Permuted", "Guarded",
				"OuterLoop", "OuterTail", "Discard", "CheckedContinuation", "CallbackLoop", "NestedCallback",
			} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, frameFixture, ".", name)
					if p.Bits != bits {
						t.Fatal("wrong target")
					}
					q, model := replayModel(t, p)
					if name == "Mixed" {
						for i, want := range []string{"uint8", "uint16"} {
							if !slices.Equal(q.Callees[i].Callees[0].TypeArgs, []string{want}) {
								t.Fatal("lost instance")
							}
						}
					}
					count := 5
					if p.Step == nil && p.InlinedLoop == "" {
						count = 3
					}
					if len(rows[name]) != count {
						t.Fatalf("%d native rows, want %d", len(rows[name]), count)
					}
					var probes strings.Builder
					for _, row := range rows[name] {
						row.compare(t, &probes, p, q)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
			t.Run("legacy", func(t *testing.T) { checkSeparateFuel(t, bits) })
		})
	}
}

// Even at zero outer visits, a legacy scan receives its own length bound.
func checkSeparateFuel(t *testing.T, bits int) {
	p := evalLoad(t, frameFixture, ".", "Contains")
	q, model := replayModel(t, p)
	var probes strings.Builder
	for k, want := range map[uint64]uint64{4: 1, 5: 0} {
		for _, r := range []*core.Program{p, q} {
			got, err := core.EvalFuel(r, []core.Value{{Slice: []uint64{2, 4}}, {Word: k}}, 0)
			if r.Bits != bits || err != nil || len(got) != 1 || got[0].Word != want {
				t.Fatal(got, err)
			}
		}
		oracleExample(&probes, fmt.Sprintf("[2,4] [] %d", k), fmt.Sprintf(".done %d", want))
	}
	checkOracleLean(t, model, probes.String())
}

func (r frameObservation) compare(t *testing.T, probes *strings.Builder, programs ...*core.Program) {
	t.Helper()
	args := fields(r.Args...).Fields
	input := strings.Trim(fmt.Sprint(r.Args), "[]")
	result := fmt.Sprint(r.Want[0])
	if programs[0].Results[0] == "bool" {
		result = fmt.Sprint(r.Want[0] != 0)
	}
	if len(r.Want) == 2 {
		result = fmt.Sprintf("(%d,%d)", r.Want[0], r.Want[1])
	}
	budgets := []int{0}
	loop := programs[0].Step != nil || programs[0].InlinedLoop != ""
	if loop {
		result = ".done " + result
		budgets = []int{0, max(0, r.Visits-1), r.Visits, r.Visits + 4}
		budgets = slices.Compact(budgets)
	}
	if r.Panic {
		result = ".panic"
	}
	for _, fuel := range budgets {
		in, out := input, result
		if loop {
			in += fmt.Sprintf(" %d", fuel)
		}
		if fuel < r.Visits {
			out = ".exhausted"
		}
		for _, p := range programs {
			got, err := core.Observe(p, args, &fuel)
			if err != nil {
				t.Fatal(err)
			}
			if !r.matches(p, got, fuel) {
				t.Fatalf("%+v fuel %d: %+v", r, fuel, got)
			}
		}
		oracleExample(probes, in, out)
	}
}

func (r frameObservation) matches(p *core.Program, got core.Execution, fuel int) bool {
	if fuel < r.Visits {
		if got.Status != core.Exhausted || got.Cause != core.ErrFuel || len(got.Results) != 0 {
			return false
		}
		if p.Step == nil {
			return len(got.Trace) == 2 && got.Trace[0].Operation == "next" &&
				got.Trace[0].Function == p.Callees[0].Function && got.Trace[0].Visit == uint64(fuel) &&
				got.Trace[1].Operation == "call" && got.Trace[1].Function == r.Name
		}
		return true
	}
	if !r.Panic {
		return got.Status == core.Returned && slices.EqualFunc(got.Results, r.Want, func(v core.Value, w uint64) bool { return v.Word == w })
	}
	if got.Status != core.Panicked || got.Cause != core.ErrDivideByZero || len(got.Results) != 0 {
		return false
	}
	if len(p.Callees) == 0 || r.Name == "Guarded" || r.Name == "CheckedContinuation" {
		return len(got.Trace) == 1 && got.Trace[0].Function == r.Name && got.Trace[0].Operation == "/"
	}
	return len(got.Trace) == 2 && got.Trace[0].Function == p.Callees[0].Function && got.Trace[0].Operation == "/" && got.Trace[1].Function == r.Name && got.Trace[1].Operation == "call"
}

func TestCallFrameValidation(t *testing.T) {
	for _, mutate := range []func(*core.Program){
		func(p *core.Program) { p.Entry.Checks[0].Args[0].ID = 1 },
		func(p *core.Program) { p.Entry.Checks[0].Args[1].ID = 2 }, // same type, disagrees with the use
		func(p *core.Program) { p.InlinedLoop = "" },
		func(p *core.Program) { p.Entry.Values[0] = p.Entry.Checks[0].Args[1] },
		func(p *core.Program) { p.Callees[0].Inputs[0] = "uint8" },
		func(p *core.Program) { p.Callees[0].Version = 1 },
		func(p *core.Program) { p.InlinedLoop = "wrong.function" },
		func(p *core.Program) { p.Callees[0].Bits = 32 + 64 - p.Bits },
	} {
		p, _ := replayModel(t, evalLoad(t, frameFixture, ".", "Wrapped"))
		mutate(p)
		if core.Validate(p) == nil {
			t.Fatal("invalid frame accepted")
		}
	}
}

// A second outstanding continuation needs residual fuel. Until the Lean
// driver supports it, reject both direct and adapter-mediated sequences.
func TestCallFrameResidualBudget(t *testing.T) {
	enterProbeModule(t, `package probe
    func spin(n uint16) uint16 { for n!=0{n--}; return n }
    func adapter(n uint16) uint16 { return spin(n) }
    func twice(n uint16) uint16 { spin(n); return spin(n) }
    func via(n uint16) uint16 { adapter(n); return adapter(n) }
    func both(n uint16) uint16 { spin(n); return adapter(n) }
    func resume(n uint16) uint16 { return spin(n)+1 }
    func child(n uint8) uint8 { for n!=0{n--}; return n }
    func twiceBytes(n uint8) uint8 { child(n); return child(n) }
    func oneByte(n uint8) uint8 { return child(n) }
    `)
	for _, name := range []string{"twice", "via", "both", "twiceBytes"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Errorf("accepted unsupported continuation %s", name)
		}
	}
	checkLoopBudget(t, evalLoad(t, ".", ".", "resume"), 3, fields(2).Fields, 1)
	p := evalLoad(t, ".", ".", "oneByte")
	checkLoopBudget(t, p, 3, fields(2).Fields, 0)
	p, _ = replayModel(t, p)
	// A discarded, otherwise well-typed second check must also fail on replay.
	extra := *p.Entry.Checks[0]
	extra.Site++
	p.Entry.Checks = append(p.Entry.Checks, &extra)
	p.Entry.Values[0] = &extra
	if core.Validate(p) == nil {
		t.Fatal("accepted a second shared call")
	}
}

// Type identities must survive callback binding even when their machine
// representations coincide.
func TestCallFrameIdentity(t *testing.T) {
	enterProbeModule(t, `package probe
    type A uint8
    type B uint8
    func step[T ~uint8](x T) T {return x+1}
    func apply[T ~uint8](x T, f func(T)T) T{return f(x)}
    func pair(x A,y B)(A,B){return apply(x,step[A]),apply(y,step[B])}
    `)
	q, _ := replayModel(t, evalLoad(t, ".", ".", "pair"))
	for i, suffix := range []string{".A", ".B"} {
		instance := q.Callees[i].Callees[0]
		if len(instance.TypeArgs) != 1 || !strings.HasSuffix(instance.TypeArgs[0], suffix) || !slices.Equal(instance.TypeArgs, q.Callees[i].TypeArgs) {
			t.Fatalf("incorrect callback binding %+v", instance)
		}
	}
}
