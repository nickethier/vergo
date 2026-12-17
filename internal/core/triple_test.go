package core_test

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const tripleFixture = "../../testdata/conformance/m36_pointers"

func TestTripleOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, tripleFixture, "TestNativeSelect")
			p := evalLoad(t, tripleFixture, ".", "Select")
			if p.Bits != bits || !p.HasMemoryTriple() {
				t.Fatal("lost triple boundary")
			}
			restored, model := replayModel(t, p)
			var probes strings.Builder
			count := 0
			for line := range strings.SplitSeq(string(raw), "\n") {
				data, ok := strings.CutPrefix(line, fmt.Sprintf("select/%d ", bits))
				if !ok {
					continue
				}
				count++
				var a, b, c, flags, result, x, y, z uint64
				if _, err := fmt.Sscan(data, &a, &b, &c, &flags, &result, &x, &y, &z); err != nil {
					t.Fatal(err)
				}
				args := []core.Value{{Word: a}, {Word: b}, {Word: c}, fields(^uint64(0)), fields(11), fields(17), {Word: flags & 1}, {Word: flags >> 1}}
				want := []core.Value{{Word: result}, fields(x), fields(y), fields(z)}
				input := fmt.Sprintf("%d %d %d ⟨%d⟩ ⟨11⟩ ⟨17⟩ %t %t", a, b, c, ^uint64(0), flags&1 != 0, flags&2 != 0)
				for _, q := range []*core.Program{p, restored} {
					if got, err := core.Eval(q, args); err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("%s: got %+v %v want %+v", input, got, err, want)
					}
				}
				oracleExample(&probes, input, fmt.Sprintf("(%d,⟨%d⟩,⟨%d⟩,⟨%d⟩)", result, x, y, z))
			}
			if count != 60 {
				t.Fatalf("%d native results", count)
			}
			if checkOracleLean(t, model, probes.String()) {
				bad := strings.Replace(model, "x5.«f_N» + 1", "x5.«f_N» + 2", 1)
				if _, out, err := check.Run(bad + pageOracleAudit); bad == model || err == nil || (!strings.Contains(out, "tactic 'rfl' failed") && !strings.Contains(out, "unsolved goals")) {
					t.Fatalf("mutant: %v %.1200s", err, out)
				}
			}
		})
	}
}

func TestTripleBoundary(t *testing.T) {
	p := evalLoad(t, tripleFixture, ".", "Select")
	for name, edit := range map[string]func(*core.Program){
		"changed partition":    func(q *core.Program) { q.Entry.Yes.Cond.Args[0].ID = 2 },
		"lost nil placeholder": func(q *core.Program) { leaf := q.Entry.Yes.Yes.Yes.Yes; leaf.Values[3] = leaf.Values[2] },
		"stale aliased snapshot": func(q *core.Program) {
			leaf := q.Entry.No.No.Yes.No.Yes.Yes
			leaf.Values[3] = &core.Expr{Op: "arg", Type: q.Inputs[5], ID: 5}
		},
		"incompatible receiver": func(q *core.Program) { q.ReadOnlyReceiver = true },
		"truncated results":     func(q *core.Program) { q.Results = q.Results[:2] },
	} {
		t.Run(name, func(t *testing.T) {
			q, _ := replayModel(t, p)
			edit(q)
			if core.Validate(q) == nil {
				t.Fatal("accepted corrupt triple")
			}
		})
	}
	for _, name := range []string{"Escape", "Leak"} {
		if _, err := core.Load(tripleFixture, ".", name); err == nil {
			t.Fatalf("admitted %s", name)
		}
	}
}

func TestTripleReferenceLifetime(t *testing.T) {
	enterProbeModule(t, `package probe
 type Box struct{ Value uint64 }
 type Empty struct{}
 func empty(a,b,c *Empty)bool{return a==c}
 func fresh(a,b,c *Box) bool{
  x,y:=new(Box),new(Box)
  return x!=y && x!=a && y!=b && x!=c
 }
 type Edges struct { Old,New *Box }
 func change(a,b,c *Box, replace bool)(bool,uint64){
  links:=Edges{Old:a, New:b}
  before:=links.Old
  if replace {links.Old=links.New}
  if links.Old==nil {links.Old=&Box{Value:5}}
  links.Old.Value++
  return before==links.Old,links.Old.Value
 }
 func read(a,b,c *Box) uint64{return c.Value}
 func loop(a,b,c *Box, flag bool){ for flag { a=b; flag=a==c } }
 func carried(a,b,c *Box, flag bool){ for flag { a,b=b,a; flag=a==c } }
 func leakField(a,b,c *Box) bool{return &a.Value==&b.Value}
 `)
	p := evalLoad(t, ".", ".", "change")
	for _, tc := range []struct{ a, b, flag, same, result, x, y uint64 }{
		{1, 2, 0, 1, 4, 4, 8}, {1, 2, 1, 0, 9, 3, 9}, {1, 1, 1, 1, 4, 4, 4}, {0, 0, 0, 0, 6, 3, 8},
	} {
		args := []core.Value{{Word: tc.a}, {Word: tc.b}, {Word: 3}, fields(3), fields(8), fields(9), {Word: tc.flag}}
		got, err := core.Execute(p, args)
		want := core.Outcome{Status: core.Returned, Results: []core.Value{{Word: tc.same}, {Word: tc.result}}, PostState: []core.Value{fields(tc.x), fields(tc.y), fields(9)}}
		if err != nil || !reflect.DeepEqual(got, want) {
			t.Fatalf("%+v: %+v %v", tc, got, err)
		}
	}
	p = evalLoad(t, ".", ".", "read")
	got, err := core.Execute(p, []core.Value{{}, {}, {}, fields(1), fields(2), fields(3)})
	if err != nil || got.Status != core.Panicked || got.Cause != core.ErrPanic {
		t.Fatalf("nil root: %+v %v", got, err)
	}
	p = evalLoad(t, ".", ".", "fresh")
	got, err = core.Execute(p, []core.Value{{Word: 3}, {Word: 4}, {Word: 5}, fields(0), fields(0), fields(0)})
	if err != nil || got.Status != core.Returned || got.Results[0].Word != 1 {
		t.Fatalf("local identities: %+v %v", got, err)
	}
	p = evalLoad(t, ".", ".", "loop")
	for _, tc := range []struct {
		c      uint64
		status core.ExecutionStatus
	}{{2, core.Exhausted}, {3, core.Returned}} {
		out, err := core.ExecuteFuel(p, []core.Value{{Word: 1}, {Word: 2}, {Word: tc.c}, fields(1), fields(2), fields(3), {Word: 1}}, 2)
		if err != nil || out.Status != tc.status {
			t.Fatalf("loop %+v: %+v %v", tc, out, err)
		}
	}
	for _, name := range []string{"carried", "leakField", "empty"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Fatalf("admitted %s", name)
		}
	}
}

func TestTripleSnapshotIsolation(t *testing.T) {
	p := evalLoad(t, tripleFixture, ".", "Select")
	// a and b alias. Updating c leaves both projections of a unchanged.
	args := []core.Value{{Word: 1}, {Word: 1}, {Word: 2}, fields(7), fields(7), fields(11), {}, {}}
	o, err := core.Execute(p, args)
	if err != nil || o.Status != core.Returned || len(o.PostState) != 3 {
		t.Fatalf("got %+v: %v", o, err)
	}
	o.PostState[0].Fields[0].Word = 42
	if args[3].Fields[0].Word != 7 || o.PostState[1].Fields[0].Word != 7 {
		t.Fatal("output snapshot shares host storage with an input or peer")
	}
}
