package core_test

import (
	"errors"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestWriterFailureSite(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, writerFixture, ".", "Transfer")
			restored, model := replayModel(t, p)
			args := []core.Value{{Word: 1}, {}, fields(9), fields(17), {Word: 4}}
			for _, q := range []*core.Program{p, restored} {
				got, err := core.Observe(q, args, nil)
				if err != nil || got.Status != core.Panicked || got.Cause != core.ErrPanic || got.Payload != nil || len(got.Results) != 0 ||
					!reflect.DeepEqual(got.PostState, []core.Value{fields(5), fields(17)}) || len(got.Trace) != 2 {
					t.Fatalf("fault: %+v %v", got, err)
				}
				site, caller := got.Trace[0], got.Trace[1]
				if site.Function != "move" || site.Operation != "nilFault" || site.Block != "entry" || caller.Function != "Transfer" || caller.Operation != "call" || caller.Block != "entry.no.yes" {
					t.Fatalf("wrong failure origin: %+v", got.Trace)
				}
				// A failure-only frame cannot be interpreted as an independent
				// successful program, including after a JSON round trip.
				if core.Validate(q.Callees[2]) == nil {
					t.Fatal("accepted faulting writer outside its owner")
				}
			}
			var probes strings.Builder
			for _, fn := range []string{"implementation", "interpreted"} {
				probes.WriteString("\nexample : (Callee2." + fn + " ⟨9⟩ ⟨0⟩ 4).toExecution (α := Unit) = .panicked .nilPointer none (some (⟨5⟩, ⟨0⟩)) := by decide\n")
			}
			oracleExample(&probes, "1 0 ⟨9⟩ ⟨17⟩ 4", ".panic (⟨5⟩,⟨17⟩)")
			checkOracleLean(t, model, probes.String())
			for name, edit := range map[string]func(*core.Program){
				"normal continuation":     func(q *core.Program) { q.Entry.No.Yes.Kind = "panic" },
				"stale pre-call snapshot": func(q *core.Program) { n := q.Entry.No.Yes; n.Values[0] = n.OnFailure[0][0] },
				"invented success":        func(q *core.Program) { q.Callees[2].Entry.Kind = "return" },
			} {
				q, _ := replayModel(t, p)
				edit(q)
				if err := core.Validate(q); err == nil {
					t.Errorf("accepted %s", name)
				}
			}
		})
	}
}

func TestOrderedDiscardedFaults(t *testing.T) {
	enterProbeModule(t, `package probe
 func divide(a,b uint64) uint64 {return a/b}
 func caller(a,b uint64) uint64 {divide(5,a); divide(7,b); return 8}
 `)
	p := evalLoad(t, ".", ".", "caller")
	restored, model := replayModel(t, p)
	for _, q := range []*core.Program{p, restored} {
		for i, a := range []uint64{0, 1} {
			got, err := core.Observe(q, []core.Value{{Word: a}, {}}, nil)
			if err != nil || got.Status != core.Panicked || got.Cause != core.ErrDivideByZero || got.PostState != nil ||
				len(got.Trace) != 2 || got.Trace[0].Operation != "/" || got.Trace[0].Function != "divide" || got.Trace[1].Index != i {
				t.Fatalf("discarded call %d: %+v %v", i, got, err)
			}
		}
	}
	var probes strings.Builder
	oracleExample(&probes, "0 0", ".panic")
	oracleExample(&probes, "1 0", ".panic")
	oracleExample(&probes, "1 1", ".done 8")
	checkOracleLean(t, model, probes.String())
}

func TestExecutionExits(t *testing.T) {
	t.Setenv("GOWORK", "off")
	cleanup := evalLoad(t, unwindFixture, ".", "Cleanup")
	panicZero, err := core.Observe(cleanup, []core.Value{{Word: 7}, {}, {Word: 1}}, nil)
	if err != nil || panicZero.Status != core.Panicked || panicZero.Payload == nil || panicZero.Payload.Word != 0 ||
		len(panicZero.Trace) != 1 || panicZero.Trace[0].Operation != "panic" || !reflect.DeepEqual(panicZero.PostState, []core.Value{{Word: 7}}) {
		t.Fatalf("panic(0): %+v %v", panicZero, err)
	}
	loop := evalLoad(t, "../../testdata/conformance/m13_control_flow", ".", "Early")
	fuel := 1
	got, err := core.Observe(loop, []core.Value{{}, {Word: 1}}, &fuel)
	if err != nil || got.Status != core.Exhausted || got.Cause != core.ErrFuel || len(got.Trace) != 1 || got.Trace[0].Visit != 1 || got.Trace[0].Operation != "next" || got.PostState != nil {
		t.Fatalf("budget: %+v %v", got, err)
	}
	invalid, err := core.Observe(loop, []core.Value{{}, {Word: 256}}, &fuel)
	if !errors.Is(err, core.ErrInvalid) || invalid.Status != 0 || invalid.Trace != nil {
		t.Fatalf("invalid: %+v %v", invalid, err)
	}
}
