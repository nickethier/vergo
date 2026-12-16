package core_test

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const framesFixture = "../../testdata/conformance/m41_frames"

func TestUnwindFrames(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			data := runNativeFixture(t, framesFixture, "TestNativeFrames")
			p := evalLoad(t, framesFixture, ".", "Across")
			restored, model := replayModel(t, p)
			var probes strings.Builder
			rows := 0
			for line := range strings.SplitSeq(string(data), "\n") {
				raw, ok := strings.CutPrefix(line, fmt.Sprintf("frames/%d ", bits))
				if !ok {
					continue
				}
				var before, n, result, after uint64
				var fail bool
				if _, err := fmt.Sscan(raw, &before, &n, &fail, &result, &after); err != nil {
					t.Fatal(err)
				}
				args := []core.Value{{Word: before}, {Word: n}, {}}
				if fail {
					args[2].Word = 1
				}
				want := []core.Value{{}, {}, {Word: result}, {Word: after}}
				for _, program := range []*core.Program{p, restored} {
					if got, err := core.Eval(program, args); err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("%s: %v %v", line, got, err)
					}
					o, err := core.Execute(program, args)
					if err != nil || o.Status != core.Returned || !reflect.DeepEqual(o.Results, want[2:3]) || !reflect.DeepEqual(o.PostState, want[3:]) {
						t.Fatalf("%s: %+v %v", line, o, err)
					}
				}
				oracleExample(&probes, fmt.Sprintf("%d %d %t", before, n, fail), fmt.Sprintf("(false,0,%d,%d)", result, after))
				rows++
			}
			if rows != 24 || p.Bits != bits {
				t.Fatalf("rows=%d bits=%d", rows, p.Bits)
			}
			if checkOracleLean(t, model, probes.String()) {
				mutant := strings.Replace(model, "+ 7", "+ 8", 1)
				if mutant == model {
					t.Fatal(model)
				}
				if _, out, err := check.Run(mutant + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
					t.Fatalf("renderer mutation: %v %.1000s", err, out)
				}
			}
		})
	}
}

func TestUnwindFrameContinuations(t *testing.T) {
	enterProbeModule(t, `package probe
    func read(p,q *uint64, local bool){
        if local {
            defer func(){ if recover()!=nil { *p+=2 } }()
        }
        *p++
        *p=*q
    }
    func run(p *uint64, local bool)(r uint64){
        defer func(){
            v:=recover()
            if _,ok:=v.(uint64);ok { r=99 }
            if v!=nil { r+=5 }
        }()
        r=1
        read(p,nil,local)
        return *p
    }
    func stop(n uint64){panic(n)}
    func caught(p *uint64, n uint64)(r uint64){
        defer func(){ if v,ok:=recover().(uint64);ok {r=v+1} }()
        stop(n)
        return 0
    }`)
	for _, tc := range []struct {
		name              string
		arg, result, cell uint64
	}{
		{"run", 0, 6, 11},    // caller recovery skips return
		{"run", 1, 13, 13},   // local recovery resumes caller
		{"caught", 0, 1, 10}, // explicit zero still asserts to uint64
	} {
		p := evalLoad(t, ".", ".", tc.name)
		got, err := core.Eval(p, []core.Value{{Word: 10}, {Word: tc.arg}})
		want := []core.Value{{}, {}, {Word: tc.result}, {Word: tc.cell}}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%+v: %v %v", tc, got, err)
		}
	}
}
