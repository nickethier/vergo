package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const localMapsFixture = "../../testdata/conformance/m34_maps"

type localMapObservation struct {
	Name           string
	A, B           []byte
	X, Y           int64
	Flag           bool
	Value          uint64
	Present, Panic bool
}

func TestLocalMaps(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"amd64": 64, "386": 32} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			data := runNativeFixture(t, localMapsFixture, "TestNativeMaps")
			rows := map[string][]localMapObservation{}
			for line := range strings.SplitSeq(string(data), "\n") {
				if raw, ok := strings.CutPrefix(line, fmt.Sprintf("maps/%d ", bits)); ok {
					var r localMapObservation
					if err := json.Unmarshal([]byte(raw), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for _, name := range []string{"Count", "Tags", "Words", "Remove", "Nil"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, localMapsFixture, ".", name)
					count := 10
					if name == "Remove" {
						count = 12
					}
					if p.Bits != bits || len(rows[name]) != count {
						t.Fatalf("bits=%d observations=%d", p.Bits, len(rows[name]))
					}
					q, model := replayModel(t, p)
					var probes strings.Builder
					for _, r := range rows[name] {
						r.compare(t, &probes, p, q)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func (r localMapObservation) compare(t *testing.T, probes *strings.Builder, ps ...*core.Program) {
	bit := func(b bool) core.Value {
		if b {
			return core.Value{Word: 1}
		}
		return core.Value{}
	}
	a, b := stringValue(string(r.A)), stringValue(string(r.B))
	x, y := core.Value{Word: uint64(r.X)}, core.Value{Word: uint64(r.Y)}
	input := leanNatList(a.Slice)
	output := fmt.Sprintf("(%d,%t)", r.Value, r.Present)
	want := []core.Value{{Word: r.Value}, bit(r.Present)}
	status := core.Returned
	var args []core.Value
	fuel := 0
	switch r.Name {
	case "Count", "Tags":
		fuel = len(r.A) + 1
		if r.Name == "Tags" {
			fuel = int(r.X) + 1
		}
		args = []core.Value{a, x}
		want = want[:1]
		input += fmt.Sprintf(" %d", r.X)
		oracleExample(probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
		input += fmt.Sprintf(" %d", fuel)
		output = fmt.Sprintf(".done %d", r.Value)
	case "Words":
		args = []core.Value{a, b, x}
		input += fmt.Sprintf(" %s %d", leanNatList(b.Slice), r.X)
	case "Remove":
		args = []core.Value{x, y, bit(r.Flag)}
		input = fmt.Sprintf("(%d) (%d) %t", r.X, r.Y, r.Flag)
	case "Nil":
		args = []core.Value{a, bit(r.Flag)}
		input += fmt.Sprintf(" %t", r.Flag)
		output = ".done " + output
		if r.Panic {
			status, want, output = core.Panicked, nil, ".panic"
		}
	}
	oracleExample(probes, input, output)
	for _, p := range ps {
		if fuel > 0 {
			short, err := core.ExecuteFuel(p, args, fuel-1)
			if err != nil || short.Status != core.Exhausted {
				t.Fatalf("%+v short: %+v %v", r, short, err)
			}
		}
		out, err := core.ExecuteFuel(p, args, fuel)
		if err != nil || out.Status != status || !reflect.DeepEqual(out.Results, want) {
			t.Fatalf("%+v: %+v %v", r, out, err)
		}
	}
}

func TestLocalMapBoundaries(t *testing.T) {
	enterProbeModule(t, `package probe
func Alias(x,y int)(string,bool) {
 m:=make(map[int]string,2)
 a:=m
 m[x]="before"
 a[y]="after"
 var empty map[int]string
 if m==nil || empty!=nil {return "bad",false}
 v,ok:=m[x]
 clear(a)
 return v,ok
}
func Opaque(a bool,k int)int{m:=make(map[int]int);if a{m=nil};return m[k]}
func Different(xs []byte,x,y byte)uint16{m:=make(map[byte]uint16);for _,k:=range xs{m[k]++};return m[x]+m[y]}
func Present(xs []byte,x byte)bool{m:=make(map[byte]uint16);for _,k:=range xs{m[k]++};_,ok:=m[x];return ok}
func Partial(k int,x uint16)uint16{m:=make(map[int]uint16);m[k]=1/x;clear(m);return m[k]}
`)
	// Milestone 99 follows the contents of a map that a variable or a loop keeps.
	for name, in := range map[string][]core.Value{
		"Opaque": {{Word: 1}, {}}, "Different": {{Slice: []uint64{3, 4, 3}}, {Word: 3}, {Word: 4}}, "Present": {{Slice: []uint64{3}}, {Word: 3}},
	} {
		want := map[string]uint64{"Opaque": 0, "Different": 3, "Present": 1}[name]
		if got, err := core.EvalFuel(evalLoad(t, ".", ".", name), in, 9); err != nil || got[0].Word != want {
			t.Fatalf("%s: got %+v %v", name, got, err)
		}
	}
	p := evalLoad(t, ".", ".", "Alias")
	for y, want := range []string{"after", "before"} {
		got, err := core.Eval(p, []core.Value{{}, {Word: uint64(y)}})
		if err != nil || !reflect.DeepEqual(got, []core.Value{stringValue(want), {Word: 1}}) {
			t.Fatalf("alias %d: %+v %v", y, got, err)
		}
	}
	out, err := core.Execute(evalLoad(t, ".", ".", "Partial"), []core.Value{{}, {}})
	if err != nil || out.Cause != core.ErrDivideByZero {
		t.Fatalf("lost discarded check: %+v %v", out, err)
	}
}
