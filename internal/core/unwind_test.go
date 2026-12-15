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

const unwindFixture = "../../testdata/conformance/m22_unwind"

func TestUnwindOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	word := func(b bool) core.Value {
		if b {
			return core.Value{Word: 1}
		}
		return core.Value{}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^TestNativeUnwind$", ".")
		cmd.Dir = unwindFixture
		data, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("%v: %s", err, data)
		}
		for _, name := range []string{"Cleanup", "Recover"} {
			p := evalLoad(t, unwindFixture, ".", name)
			model, abi, err := core.RenderWithInterface(p, "auto")
			if err != nil || abi.Adapter != core.UnwindAdapter || abi.MayPanic != (name == "Cleanup") || core.ModelAssumptions([]*core.Program{p})[core.UnwindKey] != core.UnwindAssumption {
				t.Fatalf("unwind ABI %v %v", abi, err)
			}
			var probes strings.Builder
			rows := 0
			for line := range strings.SplitSeq(string(data), "\n") {
				raw, ok := strings.CutPrefix(line, "unwind "+name+" ")
				if !ok {
					continue
				}
				var before, code, payload, result, after uint64
				var fail, panicked bool
				if _, err := fmt.Sscan(raw, &before, &code, &fail, &panicked, &payload, &result, &after); err != nil {
					t.Fatal(err)
				}
				args := []core.Value{{Word: before}, {Word: code}, word(fail)}
				outcome, err := core.Execute(p, args)
				expected := core.Outcome{Status: core.Returned, Results: []core.Value{{Word: result}}, PostState: []core.Value{{Word: after}}}
				if panicked {
					expected.Status, expected.Results, expected.Payload, expected.Cause = core.Panicked, nil, &core.Value{Word: payload}, core.ErrPanic
				}
				if err != nil || !reflect.DeepEqual(outcome, expected) {
					t.Fatalf("%s: %+v %v", line, outcome, err)
				}
				got, err := core.Eval(p, args)
				want := []core.Value{word(panicked), {Word: payload}, {Word: result}, {Word: after}}
				if err != nil || !reflect.DeepEqual(got, want) {
					t.Fatalf("%s: %v %v", line, got, err)
				}
				fmt.Fprintf(&probes, "\nexample : implementation %d %d %t = (%t, %d, %d, %d) := by decide\n", before, code, fail, panicked, payload, result, after)
				rows++
			}
			if rows != 18 {
				t.Fatalf("%d native rows", rows)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				continue
			}
			if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
				t.Fatalf("%s: %v %.1000s", name, err, out)
			}
			if name == "Cleanup" {
				mutant := strings.Replace(model, "(true, y, 0,", "(true, 0, 0,", 1)
				if _, out, err := check.Run(mutant + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
					t.Fatalf("renderer corruption: %v %.1000s", err, out)
				}
			}
		}
	}
}

func TestUnwindBoundary(t *testing.T) {
	for _, mutate := range []func(*core.Program){
		func(p *core.Program) { p.Results = p.Results[:3] },
		func(p *core.Program) { p.Entry.Yes = &core.Node{Kind: "panic"} },
		func(p *core.Program) { p.Entry.No.Values[1] = p.Entry.No.Values[2] },
		func(p *core.Program) { p.Entry.Yes.Values[3].Op = "/" },
	} {
		p := evalLoad(t, unwindFixture, ".", "Cleanup")
		mutate(p)
		if err := core.Validate(p); err == nil {
			t.Fatal("accepted broken unwind outcome")
		}
	}
}
