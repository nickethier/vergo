package core_test

import (
	"errors"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func pool(a, b uint64) core.Value {
	return core.Value{Fields: []core.Value{{Word: a}, {Word: b}}}
}

func TestTransfer(t *testing.T) {
	words := []uint64{0, 1, 2, 3, 4, 1 << 63, math.MaxUint64 - 1, math.MaxUint64}
	var inputs [][4]uint64
	for _, a := range words {
		for _, b := range words {
			for _, n := range words {
				for _, m := range words {
					inputs = append(inputs, [4]uint64{a, b, n, m})
				}
			}
		}
	}
	native := nativeTransfer(t, inputs)
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOOS", "linux")
			t.Setenv("GOARCH", arch)
			move := evalLoad(t, "../../research/fixtures", ".", "Move")
			seq := evalLoad(t, "../../research/fixtures", ".", "MoveTwice")
			if len(seq.Callees) != 1 || seq.Callees[0].Function != "Move" || len(seq.Entry.Checks) != 2 {
				t.Fatal("lost direct calls")
			}
			if len(seq.Entry.Values) != 3 || seq.Entry.Checks[1].Args[0].Op != "extract" || seq.Entry.Checks[1].Args[0].Args[0] != seq.Entry.Checks[0] {
				t.Fatal("missing call result dependency")
			}
			test := func(p *core.Program, in, want []core.Value) {
				t.Helper()
				got, err := core.Eval(p, in)
				if err != nil || !reflect.DeepEqual(got, want) {
					t.Fatalf("%s(%v): %v, %v want %v", p.Function, in, got, err, want)
				}
			}
			for i, args := range inputs {
				want := native[i]
				in := []core.Value{pool(args[0], args[1]), {Word: args[2]}}
				if args[3] == 0 {
					test(move, in, []core.Value{pool(want[0], want[1]), {Word: want[2]}})
				}
				test(seq, append(in, core.Value{Word: args[3]}), []core.Value{pool(want[3], want[4]), {Word: want[2]}, {Word: want[5]}})
			}
			for _, bad := range []core.Value{{}, {Fields: []core.Value{{Word: 1}}}, {Fields: []core.Value{{Slice: []uint64{}}, {}}}} {
				if _, err := core.Eval(move, []core.Value{bad, {}}); !errors.Is(err, core.ErrInvalid) {
					t.Fatal("accepted malformed value", bad)
				}
			}
		})
	}
}

func TestLocalStructSnapshots(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	src := `package probe
type Pair struct { A,B uint64 }
func Swap(p Pair, swap bool) (Pair,Pair) {
	saved:=p
	if swap {p.A,p.B=p.B,p.A}
	return saved,p
}
var owned *uint64
func Owner(p Pair) *uint64 {owned=&p.A;return owned}
func Touch(x *uint64) {*x++}
func Aliased(p Pair) Pair {Touch(&p.A);return p}
func Wrong(p struct{A,B complex64}) complex64 { return p.A }
`
	for file, s := range map[string]string{"go.mod": testutil.GoMod("probe"), "pair.go": src} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p := evalLoad(t, dir, ".", "Swap")
	for b, want := range []core.Value{pool(2, 5), pool(5, 2)} {
		got, err := core.Eval(p, []core.Value{pool(2, 5), {Word: uint64(b)}})
		if err != nil || !reflect.DeepEqual(got, []core.Value{pool(2, 5), want}) {
			t.Fatalf("%v %v", got, err)
		}
	}
	for _, name := range []string{"Owner", "Aliased", "Wrong"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Fatalf("accepted %s", name)
		}
	}
}

func TestInvalidRecordAndTuple(t *testing.T) {
	for name, change := range map[string]func(*core.Program){
		"negative field":     func(p *core.Program) { p.Callees[0].Entry.Cond.Args[0].ID = -1 },
		"field out of range": func(p *core.Program) { p.Callees[0].Entry.Cond.Args[0].ID = 2 },
		"wrong field type":   func(p *core.Program) { p.Callees[0].Entry.Cond.Args[0].Type = "int" },
		"record arity": func(p *core.Program) {
			p.Entry.Checks[0].Args[0] = &core.Expr{Op: "struct", Type: p.Inputs[0], Args: []*core.Expr{constant("uint64", "0")}}
		},
		"record member type": func(p *core.Program) {
			p.Entry.Checks[0].Args[0] = &core.Expr{Op: "struct", Type: p.Inputs[0], Args: []*core.Expr{constant("uint64", "0"), constant("bool", "true")}}
		},
		"extract from argument": func(p *core.Program) { p.Entry.Values[0].Args[0] = p.Entry.Checks[0].Args[0] },
		"negative result":       func(p *core.Program) { p.Entry.Values[0].ID = -1 },
		"result out of range":   func(p *core.Program) { p.Entry.Values[0].ID = 2 },
		"wrong result":          func(p *core.Program) { p.Entry.Values[0].ID = 1 },
		"wrong callee":          func(p *core.Program) { p.Entry.Values[0].Args[0].ID = 1 },
		"missing tuple type":    func(p *core.Program) { p.Entry.Checks[0].Type = p.Inputs[0] },
	} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, "../../research/fixtures", ".", "MoveTwice")
			change(p)
			if core.Validate(p) == nil {
				t.Fatal("accepted malformed IR")
			}
		})
	}
}
