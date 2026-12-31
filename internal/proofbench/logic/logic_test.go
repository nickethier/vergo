package logic

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/proofbench"
)

// Run the real _test.go declarations natively. Only the package clause
// and filename change so go run can include those functions.
func native(t *testing.T, boundaries []uint64) []byte {
	t.Helper()
	dir := t.TempDir()
	for i, name := range []string{"scalar.go", "scalar_test.go"} {
		src, err := os.ReadFile(filepath.Join("../testdata/scalar", name))
		if err != nil {
			t.Fatal(err)
		}
		src = bytes.Replace(src, []byte("package scalar"), []byte("package main"), 1)
		if err := os.WriteFile(filepath.Join(dir, fmt.Sprintf("part%d.go", i)), src, 0600); err != nil {
			t.Fatal(err)
		}
	}
	runner := fmt.Sprintf(`package main
import "os"
func main(){
 var data []byte
 emit:=func(x bool){if x{data=append(data,1)}else{data=append(data,0)}}
 for _,f:=range []func(uint8,uint8)bool{RuleGuarded,RuleInverse,RuleMax,RuleOverflow}{
  for i:=0;i<256;i++{for j:=0;j<256;j++{emit(f(uint8(i),uint8(j)))}}
 }
 bounds:=%#v
 for _,x:=range bounds{for _,y:=range bounds{emit(RuleInverse64(x,y))}}
 emit(RuleFlip(false))
 emit(RuleFlip(true))
 if _,err:=os.Stdout.Write(data);err!=nil{panic(err)}
}`, boundaries)
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(runner), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", "main.go", "part0.go", "part1.go")
	cmd.Dir = dir
	cmd.Stderr = os.Stderr
	data, err := cmd.Output()
	if err != nil {
		t.Fatal(err)
	}
	return data
}

// eval is an independent interpreter of the typed wire graph.
func eval(g proofbench.Goal, inputs ...uint64) byte {
	vals := make([]uint64, len(g.Nodes))
	for i, n := range g.Nodes {
		var x [3]uint64
		for j, id := range n.Args {
			x[j] = vals[id]
		}
		var v uint64
		var pred bool
		switch n.Op {
		case "arg":
			idx, _ := strconv.Atoi(n.Value)
			v = inputs[idx]
		case "const":
			if n.Sort == "bool" {
				pred = n.Value == "true"
			} else {
				v, _ = strconv.ParseUint(n.Value, 10, 64)
			}
		case "add":
			v = x[0] + x[1]
		case "sub":
			v = x[0] - x[1]
		case "eq":
			pred = x[0] == x[1]
		case "lt":
			pred = x[0] < x[1]
		case "le":
			pred = x[0] <= x[1]
		case "not":
			pred = x[0] == 0
		case "ite":
			if x[0] != 0 {
				v = x[1]
			} else {
				v = x[2]
			}
		default:
			panic(n.Op)
		}
		if pred {
			v = 1
		}
		if n.Sort == "u8" {
			v &= 255
		}
		vals[i] = v
	}
	return byte(vals[g.Root])
}

func TestScalarRules(t *testing.T) {
	report, err := core.Rules("../testdata/scalar", nil, ".")
	if err != nil || len(report.Errors) > 0 || len(report.Rules) != 6 {
		t.Fatalf("rules: %v %v (%d)", err, report.Errors, len(report.Rules))
	}
	graphs := map[string]proofbench.Goal{}
	for _, r := range report.Rules {
		g, err := Lower(r.Program)
		if err != nil {
			t.Fatalf("%s: %v", r.Name, err)
		}
		if g.Name != r.Name {
			t.Fatal(g.Name)
		}
		src, err := Source(g)
		if err != nil {
			t.Fatal(err)
		}
		t.Log(r.Name, src)
		graphs[r.Name] = g
		if r.Name == "RuleInverse" {
			if len(g.Nodes) != 5 {
				t.Fatalf("expected shared add: %+v", g)
			}
			r.Program.Callees[0].Entry.Values[0].Op = "*"
			if _, err := Lower(r.Program); err == nil || !strings.Contains(err.Error(), "unsupported operation") {
				t.Fatalf("unexpected multiply verdict %v", err)
			}
		}
	}
	bounds := []uint64{0, 1, 2, 255, 256, 1<<32 - 1, 1 << 32, 1<<63 - 1, 1 << 63, 1<<64 - 2, 1<<64 - 1}
	expected := native(t, bounds)
	check := func(name string, inputs ...uint64) {
		got := eval(graphs[name], inputs...)
		if len(expected) == 0 || got != expected[0] {
			t.Fatalf("%s(%v) differs from native Go: DAG returned %d", name, inputs, got)
		}
		expected = expected[1:]
	}
	for _, name := range []string{"RuleGuarded", "RuleInverse", "RuleMax", "RuleOverflow"} {
		for x := range uint64(256) {
			for y := range uint64(256) {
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
	if len(expected) != 0 || eval(graphs["RuleOverflow"], 255, 1) != 0 {
		t.Fatal("incomplete oracle or missing counterexample")
	}
}

func TestMalformedSource(t *testing.T) {
	for _, n := range []proofbench.Node{
		{Op: "arg", Sort: "bool", Value: "1", Args: []int{}},
		{Op: "const", Sort: "bool", Value: "true) sorry", Args: []int{}},
		{Op: "not", Sort: "bool", Args: []int{1}},
		{Op: "lt", Sort: "bool", Args: []int{0, 0}},
		{Op: "eq", Sort: "bool", Args: []int{0}},
		{Op: "ite", Sort: "bool", Args: []int{0, 0}},
		{Op: "const", Sort: "bool", Value: "false"},
	} {
		g := proofbench.Goal{Inputs: []string{"bool"}, Nodes: []proofbench.Node{{Op: "arg", Sort: "bool", Value: "0", Args: []int{}}, n}, Root: 1}
		if _, err := Source(g); err == nil {
			t.Errorf("accepted %+v", n)
		}
	}
}
