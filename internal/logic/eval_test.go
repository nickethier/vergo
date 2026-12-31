package logic

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/proofbench"
	pilot "github.com/nickethier/vergo/internal/proofbench/logic"
)

func TestEvalImplication(t *testing.T) {
	o, err := New(Spec{
		Width: 32, Inputs: []Sort{Bool, Bool, BV64, BV8},
		Nodes: []Node{
			{Op: Arg, Sort: Bool},
			{Op: Arg, Sort: Bool, Value: 1},
			{Op: Arg, Sort: BV64, Value: 2},
			{Op: Const, Sort: BV64, Value: 1 << 63},
			{Op: Lt, Sort: Bool, Args: []uint32{2, 3}},
		},
		Assumptions: []uint32{0, 1}, Conclusion: 4,
	})
	if err != nil {
		t.Fatal(err)
	}
	for _, in := range [][]uint64{{1, 1, 1 << 63, 0}, {1, 1, 1<<63 - 1, 255}, {0, 1, 1 << 63, 0}, {1, 0, 1 << 63, 0}} {
		want := in[0] == 0 || in[1] == 0 || in[2] < 1<<63
		if got, err := o.Eval(in); err != nil || got != want {
			t.Errorf("Eval(%v) = %v, %v, want %v", in, got, err, want)
		}
	}
	// Even unused inputs and vacuous implications need valid assignments.
	for _, in := range [][]uint64{nil, {0, 0, 0, 0, 0}, {0, 2, 0, 0}, {0, 0, 0, 256}} {
		if _, err := o.Eval(in); err == nil {
			t.Errorf("accepted %v", in)
		}
	}
	if _, err := new(Obligation).Eval(nil); err == nil {
		t.Error("accepted zero obligation")
	}
}

// RuleFlip exercises double negation only. Check a single negation and
// both outcomes of Boolean equality independently.
func TestEvalNegation(t *testing.T) {
	o, err := New(Spec{
		Width: 64, Inputs: []Sort{Bool},
		Nodes: []Node{
			{Op: Arg, Sort: Bool},
			{Op: Const, Sort: Bool, Value: 1},
			{Op: Eq, Sort: Bool, Args: []uint32{0, 1}},
			{Op: Not, Sort: Bool, Args: []uint32{2}},
		},
		Conclusion: 3,
	})
	if err != nil {
		t.Fatal(err)
	}
	for x := range uint64(2) {
		if got, err := o.Eval([]uint64{x}); err != nil || got != (x == 0) {
			t.Errorf("Eval(%d) = %v, %v", x, got, err)
		}
	}
}

// Adapt the pilot's typed test corpus without depending on its wire format
// or its lowering code in production.
func pilotSpec(t *testing.T, g proofbench.Goal) Spec {
	t.Helper()
	sorts := map[string]Sort{"u8": BV8, "u64": BV64, "bool": Bool}
	ops := map[string]Op{"arg": Arg, "const": Const, "add": Add, "sub": Sub, "lt": Lt, "le": Le, "eq": Eq, "not": Not, "ite": Ite}
	s := Spec{Width: 64, Conclusion: uint32(g.Root)}
	for _, input := range g.Inputs {
		s.Inputs = append(s.Inputs, sorts[input])
	}
	for _, n := range g.Nodes {
		node := Node{Op: ops[n.Op], Sort: sorts[n.Sort]}
		for _, child := range n.Args {
			node.Args = append(node.Args, uint32(child))
		}
		switch n.Value {
		case "", "false":
		case "true":
			node.Value = 1
		default:
			v, err := strconv.ParseUint(n.Value, 10, 64)
			if err != nil {
				t.Fatal(err)
			}
			node.Value = v
		}
		s.Nodes = append(s.Nodes, node)
	}
	return s
}

const scalarDir = "../proofbench/testdata/scalar"

// Compile the real rules with an oracle driver. The package clause and
// filenames change so go run can include the _test.go declarations.
func scalarOracle(t *testing.T, bounds []uint64) []byte {
	t.Helper()
	dir := t.TempDir()
	for i, name := range []string{"scalar.go", "scalar_test.go"} {
		src, err := os.ReadFile(filepath.Join(scalarDir, name))
		if err != nil {
			t.Fatal(err)
		}
		src = bytes.Replace(src, []byte("package scalar"), []byte("package main"), 1)
		if err := os.WriteFile(filepath.Join(dir, fmt.Sprintf("part%d.go", i)), src, 0600); err != nil {
			t.Fatal(err)
		}
	}
	driver := fmt.Sprintf(`package main
import "os"
func main(){
 var data []byte
 emit:=func(x bool){if x{data=append(data,1)}else{data=append(data,0)}}
 for x:=range 256 { for y:=range 256 {
  a,b:=uint8(x),uint8(y)
  emit(RuleGuarded(a,b))
  emit(RuleInverse(a,b))
  emit(RuleMax(a,b))
  emit(RuleOverflow(a,b))
 }}
 bounds:=%#v
 for _,x:=range bounds{for _,y:=range bounds{emit(RuleInverse64(x,y))}}
 emit(RuleFlip(false))
 emit(RuleFlip(true))
 if _,err:=os.Stdout.Write(data);err!=nil{panic(err)}
}`, bounds)
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(driver), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "go", "run", "main.go", "part0.go", "part1.go")
	cmd.Dir = dir
	cmd.Stderr = os.Stderr
	data, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	return data
}

func TestEvalAgainstGo(t *testing.T) {
	report, err := core.Rules(scalarDir, nil, ".")
	if err != nil || len(report.Errors) > 0 || len(report.Rules) != 6 {
		t.Fatalf("rules: %v %v (%d)", err, report.Errors, len(report.Rules))
	}
	goals := map[string]*Obligation{}
	for _, r := range report.Rules {
		g, err := pilot.Lower(r.Program)
		if err != nil {
			t.Fatal(err)
		}
		o, err := New(pilotSpec(t, g))
		if err != nil {
			t.Fatal(err)
		}
		goals[r.Name] = o
	}
	bounds := []uint64{0, 1, 2, 255, 256, 1<<32 - 1, 1 << 32, 1<<63 - 1, 1 << 63, 1<<64 - 2, 1<<64 - 1}
	want := scalarOracle(t, bounds)
	check := func(name string, inputs ...uint64) {
		got, err := goals[name].Eval(inputs)
		if err != nil || len(want) == 0 || got != (want[0] == 1) {
			t.Fatalf("%s(%v) differs from Go: got %v, %v", name, inputs, got, err)
		}
		want = want[1:]
	}
	for x := range uint64(256) {
		for y := range uint64(256) {
			for _, name := range []string{"RuleGuarded", "RuleInverse", "RuleMax", "RuleOverflow"} {
				check(name, x, y)
			}
		}
	}
	for _, x := range bounds {
		for _, y := range bounds {
			check("RuleInverse64", x, y)
		}
	}
	check("RuleFlip", 0)
	check("RuleFlip", 1)
	if len(want) != 0 {
		t.Fatal("unconsumed Go results")
	}
}
