package core_test

import (
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// Independent native oracle. Number live objects by order of first
// occurrence. The compiler instead uses the first matching root index.
const nativeRoots = `package probe

import (
	"fmt"
	"testing"
)

func TestNativeRoots(t *testing.T) {
	var ids [4]int
	var visit func(int, int)
	visit = func(i, n int) {
		if i < len(ids) {
			for id := 0; id <= n+1; id++ {
				ids[i] = id
				visit(i+1, max(n, id))
			}
			return
		}
		for name, fn := range map[string]func(a, b, c, d *Cell) uint64{"Inline": Inline, "Extracted": Extracted, "Reverse": Reverse} {
			var ptrs [4]*Cell
			var cells [5]*Cell
			var values [4]uint64
			for i, id := range ids {
				values[i] = uint64(i + 1)
				if id != 0 && cells[id] == nil {
					cells[id] = &Cell{Inner{values[i]}}
				}
				ptrs[i] = cells[id]
			}
			result := fn(ptrs[0], ptrs[1], ptrs[2], ptrs[3])
			for i, p := range ptrs {
				if p != nil {
					values[i] = p.I.N
				}
			}
			fmt.Println(name, ids[0], ids[1], ids[2], ids[3], result, values[0], values[1], values[2], values[3])
		}
	}
	visit(0, 0)
}
`

func TestFourRootStore(t *testing.T) {
	const body = `func %s(a,b,c,d *Cell)uint64{
        if a==nil||c==nil{return 0}
        old:=*a
        %s
        n:=old.I.N
        if b!=nil{n+=b.I.N}
        if d!=nil{n+=d.I.N}
        return n
    }
`
	const stores = "a.I.N=5; c.I.N=9"
	enterProbeModule(t, `package probe
    type Inner struct{N uint64}
    type Cell struct{I Inner}
    func write(a,c *Cell){`+stores+`}
`+fmt.Sprintf(body, "Inline", stores)+fmt.Sprintf(body, "Extracted", "write(a,c)")+fmt.Sprintf(body, "Reverse", "c.I.N=9; a.I.N=5"))
	if err := os.WriteFile("oracle_test.go", []byte(nativeRoots), 0600); err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, ".", "TestNativeRoots")
			expected := map[[4]uint64][5]uint64{}
			for _, name := range []string{"Inline", "Extracted", "Reverse"} {
				t.Run(name, func(t *testing.T) {
					p := evalLoad(t, ".", ".", name)
					restored, model := replayModel(t, p)
					if p.Bits != bits || p.MemoryWidth() != 4 || p.HasMemoryPair() || p.HasMemoryTriple() {
						t.Fatal("incorrect memory domain")
					}
					var probes strings.Builder
					seen := make(map[[4]uint64]bool)
					for line := range strings.SplitSeq(string(raw), "\n") {
						data, ok := strings.CutPrefix(line, name+" ")
						if !ok {
							continue
						}
						var ids [4]uint64
						var y [5]uint64
						if _, err := fmt.Sscan(data, &ids[0], &ids[1], &ids[2], &ids[3], &y[0], &y[1], &y[2], &y[3], &y[4]); err != nil {
							t.Fatal(err)
						}
						if seen[ids] {
							t.Fatalf("duplicate partition %v", ids)
						}
						seen[ids] = true
						if name == "Inline" {
							expected[ids] = y
						}
						changed := name == "Reverse" && ids[0] != 0 && ids[0] == ids[2]
						if original, ok := expected[ids]; !ok || (original != y) != changed {
							t.Fatalf("partition %v: original %v, got %v, expected change %t", ids, original, y, changed)
						}
						args := make([]core.Value, 8)
						want := []core.Value{{Word: y[0]}}
						for i, id := range ids {
							args[i].Word = id
							args[i+4].Fields = []core.Value{fields(uint64(i + 1))}
							want = append(want, core.Value{Fields: []core.Value{fields(y[i+1])}})
						}
						for _, q := range []*core.Program{p, restored} {
							if got, err := core.Eval(q, args); err != nil || !reflect.DeepEqual(got, want) {
								t.Fatalf("%v: got %+v %v want %+v", ids, got, err, want)
							}
						}
						input := fmt.Sprintf("%d %d %d %d ⟨⟨1⟩⟩ ⟨⟨2⟩⟩ ⟨⟨3⟩⟩ ⟨⟨4⟩⟩", ids[0], ids[1], ids[2], ids[3])
						output := fmt.Sprintf("(%d,⟨⟨%d⟩⟩,⟨⟨%d⟩⟩,⟨⟨%d⟩⟩,⟨⟨%d⟩⟩)", y[0], y[1], y[2], y[3], y[4])
						oracleExample(&probes, input, output)
					}
					if len(seen) != 52 {
						t.Fatalf("%d partitions", len(seen))
					}
					checkOracleLean(t, model, probes.String())
				})
			}
		})
	}
}

func TestRecordCallState(t *testing.T) {
	enterProbeModule(t, `package probe
 type Cell struct{N uint64}
 func write(a,b,c *Cell){a.N+=2; b.N++; c.N=a.N}
 func read(x *Cell)uint64{return x.N}
 func Apply(a,b,c *Cell)uint64{write(b,a,c); return read(b)}
 func Repeat(a,b,c *Cell,n uint8){for n>0 {write(b,a,c); n--}}
 `)
	for _, name := range []string{"Apply", "Repeat"} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, ".", ".", name)
			q, model := replayModel(t, p)
			_, abi, err := core.RenderWithInterface(q, "auto")
			if err != nil || !abi.ValidScalarHelpers() || abi.MemoryWidth() != 3 {
				t.Fatalf("invalid helper receipt: %v", err)
			}
			var probes strings.Builder
			for _, tc := range []struct {
				ids    [3]uint64
				post   [3]uint64
				result uint64
				fault  bool
			}{
				{[3]uint64{1, 2, 3}, [3]uint64{4, 9, 9}, 9, false},
				{[3]uint64{1, 1, 2}, [3]uint64{6, 6, 6}, 6, false},
				{[3]uint64{1, 2, 1}, [3]uint64{9, 9, 9}, 9, false},
				{[3]uint64{1, 1, 0}, [3]uint64{6, 6, 11}, 0, true},
				{[3]uint64{0, 2, 3}, [3]uint64{3, 9, 11}, 0, true},
			} {
				a, b, c := tc.ids[0], tc.ids[1], tc.ids[2]
				x, y, z := tc.post[0], tc.post[1], tc.post[2]
				args := []core.Value{{Word: a}, {Word: b}, {Word: c}, fields(3), fields(7), fields(11)}
				input := fmt.Sprintf("%d %d %d ⟨3⟩ ⟨7⟩ ⟨11⟩", a, b, c)
				output := fmt.Sprintf(".done (%d,⟨%d⟩,⟨%d⟩,⟨%d⟩)", tc.result, x, y, z)
				status := core.Returned
				if tc.fault {
					status = core.Panicked
					output = fmt.Sprintf(".panic (⟨%d⟩,⟨%d⟩,⟨%d⟩)", x, y, z)
				}
				if name == "Repeat" {
					args = append(args, core.Value{Word: 1})
					input += " 1 2"
					output = fmt.Sprintf(".done ⟨%d⟩ ⟨%d⟩ ⟨%d⟩", x, y, z)
					if tc.fault {
						output = strings.Replace(output, ".done", ".panic", 1)
					}
				}
				for _, program := range []*core.Program{p, q} {
					o, err := core.ExecuteFuel(program, args, 2)
					if err != nil || o.Status != status || !reflect.DeepEqual(o.PostState, []core.Value{fields(x), fields(y), fields(z)}) || (!tc.fault && name == "Apply" && o.Results[0].Word != tc.result) {
						t.Fatalf("%s: %+v %v", input, o, err)
					}
				}
				oracleExample(&probes, input, output)
			}
			checkOracleLean(t, model, probes.String())
		})
	}
}

func TestRecordIdentityValidation(t *testing.T) {
	enterProbeModule(t, `package probe
 type Cell struct{ N uint64 }
 type Other struct{ N uint64 }
 func Same(a,b,c,d *Cell)bool{return a==d}
 func More(a,b,c,d,e *Cell)bool{return a==e}
 func One(a *Cell)bool{return a==nil}
 func Mixed(a,b,c *Cell,d *Other){}
 func Leak(a,b,c,d *Cell)bool{return &a.N==&b.N}
 `)
	for _, name := range []string{"Mixed", "Leak"} {
		if _, err := core.LoadMemory(".", ".", name); err == nil {
			t.Fatalf("admitted %s", name)
		}
	}
	p := evalLoad(t, ".", ".", "Same")
	for name, w := range map[string]int{"One": 1, "More": 5} {
		q := evalLoad(t, ".", ".", name)
		if q.Version != p.Version || q.MemoryWidth() != w {
			t.Fatalf("inconsistent record ABI for %s", name)
		}
	}
	for name, mutate := range map[string]func(*core.Program){
		"stale identity":      func(q *core.Program) { q.Entry.Yes.Yes.Yes.Cond.Args[0].ID = 4 },
		"renumbered identity": func(q *core.Program) { q.Entry.Yes.Yes.Yes.Cond.Args[0].ID = 2 },
		"nil alias":           func(q *core.Program) { n := q.Entry.Yes.Yes.Yes.Yes; n.Values[4] = n.Values[1] },
		"stale snapshot": func(q *core.Program) {
			n := q.Entry.No.No.Yes.No.Yes.No.Yes
			n.Values[4] = &core.Expr{Op: "arg", Type: q.Inputs[7], ID: 7}
		},
		"escaped reference": func(q *core.Program) {
			n := q.Entry.No.No.Yes.No.Yes.No.Yes
			n.Values[4] = &core.Expr{Op: "local-reference", Type: q.Inputs[7], ID: 0}
		},
		"forged width": func(q *core.Program) { q.Inputs[3] = q.Inputs[4] },
	} {
		t.Run(name, func(t *testing.T) {
			q, _ := replayModel(t, p)
			mutate(q)
			if core.Validate(q) == nil {
				t.Fatal("accepted malformed reference")
			}
		})
	}
}

func TestUnaryRecordStore(t *testing.T) {
	enterProbeModule(t, `package probe
    type Cell struct{N uint64}
    func increment(p *Cell){p.N++}
    func Apply(p *Cell){increment(p)}
    func Twice(a,b *Cell){increment(a);increment(b)}
    `)
	for _, name := range []string{"Apply", "Twice"} {
		p := evalLoad(t, ".", ".", name)
		restored, model := replayModel(t, p)
		_, receipt, err := core.RenderWithInterface(restored, "auto")
		if err != nil || !receipt.ValidScalarHelpers() || !receipt.ValidFailureState() {
			t.Fatalf("%s: bad unary writer receipt: %v", name, err)
		}
		var probes strings.Builder
		args := []core.Value{{Word: 1}, fields(4)}
		state := []core.Value{fields(5)}
		status := core.Returned
		if name == "Apply" {
			oracleExample(&probes, "1 ⟨4⟩", ".done ⟨5⟩")
			oracleExample(&probes, "0 ⟨4⟩", ".panic ⟨4⟩")
		} else {
			args = []core.Value{{Word: 1}, {}, fields(4), fields(8)}
			state = append(state, fields(8))
			status = core.Panicked
			oracleExample(&probes, "1 0 ⟨4⟩ ⟨8⟩", ".panic (⟨5⟩,⟨8⟩)")
			oracleExample(&probes, "1 1 ⟨4⟩ ⟨8⟩", ".done (⟨6⟩,⟨6⟩)")
		}
		for _, q := range []*core.Program{p, restored} {
			out, err := core.Execute(q, args)
			if err != nil || out.Status != status || !reflect.DeepEqual(out.PostState, state) {
				t.Fatalf("%s: %+v %v", name, out, err)
			}
		}
		checkOracleLean(t, model, probes.String())
	}
}

func TestNestedStoreValueCopy(t *testing.T) {
	enterProbeModule(t, `package probe
    type Inner struct{ N uint64 }
    type Cell struct{ I Inner }
    func Copy(a,b *Cell)uint64{
        tmp:=a.I
        tmp.N++
        b.I=tmp
        return a.I.N
    }
    `)
	p := evalLoad(t, ".", ".", "Copy")
	cell := func(n uint64) core.Value { return core.Value{Fields: []core.Value{fields(n)}} }
	for _, id := range []uint64{1, 2} {
		got, err := core.Eval(p, []core.Value{{Word: 1}, {Word: id}, cell(7), cell(42)})
		n := uint64(7)
		if id == 1 {
			n++
		}
		if err != nil || !reflect.DeepEqual(got, []core.Value{{Word: n}, cell(n), cell(8)}) {
			t.Fatalf("%+v %v", got, err)
		}
	}
}
