package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const mutableFixture = "../../testdata/conformance/m30_mutable"

type mutableRow struct {
	Name          string
	A, B, N       uint64
	Before, After [2][]uint64
	Panic         bool
}

func TestMutableOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cmd := exec.Command("go", "test", "-run", "^TestNativeMutable$", "-count=1", "-v", ".")
			cmd.Dir = mutableFixture
			data, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%v: %s", err, data)
			}
			rows := map[string][]mutableRow{}
			for line := range strings.SplitSeq(string(data), "\n") {
				if raw, ok := strings.CutPrefix(line, fmt.Sprintf("mutable/%d ", bits)); ok {
					var r mutableRow
					if err := json.Unmarshal([]byte(raw), &r); err != nil {
						t.Fatal(err)
					}
					rows[r.Name] = append(rows[r.Name], r)
				}
			}
			for name, want := range map[string]int{"Cycle": 15, "Advance": 15, "Bump": 6} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, mutableFixture, ".", name)
					if p.Bits != bits || len(rows[name]) != want {
						t.Fatalf("bits=%d rows=%d", p.Bits, len(rows[name]))
					}
					restored, model := replayModel(t, p)
					var probes strings.Builder
					for _, r := range rows[name] {
						r.compare(t, &probes, p, restored)
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func (r mutableRow) state(xs [2][]uint64) ([]core.Value, string) {
	if r.Name == "Bump" {
		return []core.Value{{Slice: xs[0]}}, strings.ReplaceAll(fmt.Sprint(xs[0]), " ", ",")
	}
	rep := func(x []uint64) string {
		if r.Name == "Advance" {
			return fmt.Sprintf("⟨%d⟩", x[0])
		}
		return fmt.Sprintf("⟨%t,%d,%t,%d⟩", x[0] != 0, x[1], x[2] != 0, x[3])
	}
	return []core.Value{fields(xs[0]...), fields(xs[1]...)}, rep(xs[0]) + " " + rep(xs[1])
}

func (r mutableRow) compare(t *testing.T, probes *strings.Builder, programs ...*core.Program) {
	t.Helper()
	args, input := r.state(r.Before)
	want, output := r.state(r.After)
	if r.Name != "Bump" {
		args = append([]core.Value{{Word: r.A}, {Word: r.B}}, args...)
		input = fmt.Sprintf("%d %d %s", r.A, r.B, input)
	}
	args = append(args, core.Value{Word: r.N})
	visits := int(r.N) + 1
	if r.Name == "Advance" && r.N > 0 {
		visits--
		if r.A == 0 && r.N > 1 {
			visits = 1
		}
	} else if r.Panic {
		visits = 1
	}
	status := core.Returned
	if r.Panic {
		status = core.Panicked
		output = ".panic " + output
	} else {
		output = ".done " + output
	}
	for _, p := range programs {
		o, err := core.ExecuteFuel(p, args, visits)
		if err != nil || o.Status != status || len(o.Results) != 0 || !reflect.DeepEqual(o.PostState, want) {
			t.Fatalf("%+v got %+v %v", r, o, err)
		}
		short, err := core.ExecuteFuel(p, args, visits-1)
		if err != nil || short.Status != core.Exhausted || short.PostState != nil {
			t.Fatalf("%+v short %+v %v", r, short, err)
		}
		vs, err := core.Eval(p, args)
		if r.Panic {
			cause := core.ErrPanic
			if r.Name == "Bump" {
				cause = core.ErrInvalid
			}
			if vs != nil || err != cause {
				t.Fatalf("legacy panic %v %v", vs, err)
			}
		} else if err != nil || !reflect.DeepEqual(vs, want) {
			t.Fatalf("legacy return %v %v", vs, err)
		}
	}
	oracleExample(probes, fmt.Sprintf("%s %d %d", input, r.N, visits), output)
	oracleExample(probes, fmt.Sprintf("%s %d %d", input, r.N, visits-1), ".exhausted")
}

func TestMutableValidation(t *testing.T) {
	for _, tc := range []struct {
		name   string
		change func(*core.Program)
	}{
		{"Cycle", func(p *core.Program) { p.FailureState = false }},
		{"Cycle", func(p *core.Program) { p.Step.No.No.Yes.No.Values[1] = p.Entry.No.No.No.Values[2] }},
		{"Advance", func(p *core.Program) { p.Step.No.Yes.Yes.Yes.Values[0] = p.Entry.No.Yes.Values[1] }},
		{"Bump", func(p *core.Program) { p.Step.Yes.Values[1] = p.Entry.Values[1] }},
	} {
		p := evalLoad(t, mutableFixture, ".", tc.name)
		restored, _ := replayModel(t, p)
		tc.change(restored)
		if core.Validate(restored) == nil {
			t.Fatalf("accepted inconsistent %s state", tc.name)
		}
	}
}

func TestMutableLateFault(t *testing.T) {
	enterProbeModule(t, `package probe
 func Sweep(xs []uint64, n uint8){ for i:=uint8(0);i<n;i++ {xs[int(i)]++} }
 func Finish(m,other map[bool]uint64,n uint8){
 for n>0 {m[true]++; if n==1 {other[false]=2}; n--}
 }
 `)
	for _, tc := range []struct {
		name, input, output string
		args, want          []core.Value
		cause               error
	}{
		{"Sweep", "[1,2] 3 3", ".panic [2,3]", []core.Value{{Slice: []uint64{1, 2}}, {Word: 3}}, []core.Value{{Slice: []uint64{2, 3}}}, core.ErrBounds},
		{"Finish", "1 0 ⟨false,0,false,0⟩ ⟨false,0,false,0⟩ 3 3", ".panic ⟨false,0,true,3⟩ ⟨false,0,false,0⟩", []core.Value{{Word: 1}, {}, fields(0, 0, 0, 0), fields(0, 0, 0, 0), {Word: 3}}, []core.Value{fields(0, 0, 1, 3), fields(0, 0, 0, 0)}, core.ErrPanic},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := evalLoad(t, ".", ".", tc.name)
			restored, model := replayModel(t, p)
			for _, q := range []*core.Program{p, restored} {
				o, err := core.ExecuteFuel(q, tc.args, 3)
				if err != nil || o.Status != core.Panicked || o.Cause != tc.cause || !reflect.DeepEqual(o.PostState, tc.want) {
					t.Fatalf("got %+v %v", o, err)
				}
			}
			var probes strings.Builder
			oracleExample(&probes, tc.input, tc.output)
			checkOracleLean(t, model, probes.String())
		})
	}
}

func TestMutableLoopHelper(t *testing.T) {
	enterProbeModule(t, `package probe
 type Cell struct{ N uint64 }
 func inc(n uint64) uint64 { return n+1 }
 func bump(a,b *Cell) { a.N++; b.N++ }
 func Guard(a,b *Cell,n uint8) {
    if a==nil || b==nil {return}
    for n>0 { a.N=inc(a.N); n-- }
 }
 func Both(a,b *Cell,n uint8) {
    for n>0 { bump(a,b); n-- }
 }
 `)
	for name, want := range map[string]uint64{"Guard": 9, "Both": 11} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, ".", ".", name)
			q, model := replayModel(t, p)
			_, receipt, err := core.RenderWithInterface(q, "auto")
			if err != nil || !receipt.ValidScalarHelpers() {
				t.Fatalf("invalid loop helper receipt: %v", err)
			}
			var probes strings.Builder
			if name == "Both" {
				receipt.Slots[len(receipt.Slots)-1].GoType = "uint64"
				if receipt.ValidScalarHelpers() {
					t.Fatal("accepted malformed writer slot")
				}
				oracleExample(&probes, "1 0 ⟨7⟩ ⟨22⟩ 2 1", ".panic ⟨8⟩ ⟨22⟩")
			}
			for _, prog := range []*core.Program{p, q} {
				if name == "Both" {
					got, err := core.ExecuteFuel(prog, []core.Value{{Word: 1}, {}, fields(7), fields(22), {Word: 2}}, 1)
					if err != nil || got.Status != core.Panicked || !reflect.DeepEqual(got.PostState, []core.Value{fields(8), fields(22)}) {
						t.Fatalf("writer failure: %+v %v", got, err)
					}
				}
				got, err := core.ExecuteFuel(prog, []core.Value{{Word: 1}, {Word: 1}, fields(7), fields(22), {Word: 2}}, 3)
				if err != nil || got.Status != core.Returned || !reflect.DeepEqual(got.PostState, []core.Value{fields(want), fields(want)}) {
					t.Fatalf("%+v %v", got, err)
				}
			}
			oracleExample(&probes, "1 1 ⟨7⟩ ⟨22⟩ 2 3", fmt.Sprintf(".done ⟨%d⟩ ⟨%d⟩", want, want))
			checkOracleLean(t, model, probes.String())
		})
	}
}
