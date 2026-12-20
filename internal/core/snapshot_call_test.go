package core_test

import (
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestReaderBoundary(t *testing.T) {
	enterProbeModule(t, `package probe
type Cell struct{ N uint64 }
func read(c *Cell) uint64 {return c.N}
func constant[T ~uint64]() uint64 {return 1}
func observe(a,b *Cell) uint64 {
 if a==nil || b==nil {return 0}
 before:=read(b)
 a.N=constant[uint64]()
 return before+read(b)
}
func isNil(m map[bool]uint64) bool {return m==nil}
func branch(m map[bool]uint64) bool {return isNil(m)}
func get(m map[bool]uint64,k bool) uint64 {
 x,ok:=m[k]; if !ok{return 8}; return x
}
func lookup(m map[bool]uint64,k bool) uint64 {return get(m,k)}
func choose(m map[bool]uint64, k bool) uint64 {var fn func(map[bool]uint64,bool)uint64; return fn(m,k)}
`)
	for _, name := range []string{"branch", "choose"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	p := evalLoad(t, ".", ".", "observe")
	got, err := core.Execute(p, []core.Value{{Word: 1}, {Word: 1}, fields(8), fields(99)})
	if err != nil || got.Status != core.Returned || got.Results[0].Word != 9 {
		t.Fatalf("%+v %v", got, err)
	}
	// An unused check in the reader still makes a call after a store unsafe.
	x := p.Callees[0].Entry.Values[0]
	div := &core.Expr{Op: "/", Type: "uint64", Args: []*core.Expr{x, x}}
	p.Callees[0].Entry.Checks = append(p.Callees[0].Entry.Checks, div)
	if err := core.Validate(p.Callees[0]); err != nil {
		t.Fatalf("bad test helper: %v", err)
	}
	if err := core.Validate(p); err == nil {
		t.Fatal("accepted fallible reader")
	}
	m := evalLoad(t, ".", ".", "lookup")
	for _, tc := range []struct{ id, present, want uint64 }{{0, 1, 8}, {1, 0, 8}, {1, 1, 0}} {
		got, err := core.Execute(m, []core.Value{{Word: tc.id}, {}, fields(tc.present, 0, 0, 0), fields(0, 0, 0, 0), {}})
		if err != nil || got.Status != core.Returned || got.Results[0].Word != tc.want {
			t.Fatalf("%+v %v", got, err)
		}
	}
}

// A single source map still has two wire roots. Its scalar argument and
// the padding snapshot must survive independently across the reader call.
func TestSingleMapReader(t *testing.T) {
	enterProbeModule(t, `package probe
func get(m map[bool]uint64) uint64 { return m[true] }
func update(m map[bool]uint64, v uint64) uint64 {
	if m != nil { m[true] = v }
	return get(m)
}
`)
	p := evalLoad(t, ".", ".", "update")
	q, model := replayModel(t, p)
	var probes strings.Builder
	before, padding := [4]uint64{0, 0, 1, 3}, [4]uint64{1, 7, 1, 8}
	updated := [4]uint64{0, 0, 1, 11}
	for _, tc := range []struct {
		id, peer, result uint64
		first, second    [4]uint64
	}{
		{0, 2, 0, before, padding},
		{1, 2, 11, updated, padding},
		{1, 1, 11, updated, updated},
	} {
		args := []core.Value{{Word: tc.id}, {Word: tc.peer}, fields(before[:]...), fields(padding[:]...), {Word: 11}}
		want := []core.Value{{Word: tc.result}, fields(tc.first[:]...), fields(tc.second[:]...)}
		input := fmt.Sprintf("%d %d %s %s 11", tc.id, tc.peer, mapSnapshot(before), mapSnapshot(padding))
		for _, prog := range []*core.Program{p, q} {
			got, err := core.Eval(prog, args)
			if err != nil || !reflect.DeepEqual(got, want) {
				t.Fatalf("%s: got %+v %v, want %+v", input, got, err, want)
			}
		}
		oracleExample(&probes, input, fmt.Sprintf("(%d,%s,%s)", tc.result, mapSnapshot(tc.first), mapSnapshot(tc.second)))
	}
	checkOracleLean(t, model, probes.String())
}
