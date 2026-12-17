package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/joins"
)

const joinsFixture = "testdata/joins"

type joinSample struct {
	Name         string
	Args, Values []int64
	Panicked     bool
}

func nativeJoins(t *testing.T, bits int) []joinSample {
	t.Helper()
	raw := runNativeFixture(t, joinsFixture, "TestNative")
	for line := range bytes.Lines(raw) {
		if data, ok := bytes.CutPrefix(line, []byte(fmt.Sprintf("joins/%d: ", bits))); ok {
			var samples []joinSample
			if err := json.Unmarshal(data, &samples); err != nil {
				t.Fatal(err)
			}
			return samples
		}
	}
	t.Fatalf("missing %d-bit observations: %.500s", bits, raw)
	return nil
}

type joinSize struct {
	nodes, instructions, blocks, jsonBytes, leanBytes int
}

func measureJoins(t *testing.T, p *core.Program, model string) joinSize {
	t.Helper()
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	size := joinSize{blocks: len(p.Blocks), jsonBytes: len(data), leanBytes: len(model)}
	var expr func(*core.Expr)
	expr = func(e *core.Expr) {
		if e == nil {
			return
		}
		size.instructions++
		for _, a := range e.Args {
			expr(a)
		}
	}
	var node func(*core.Node)
	node = func(n *core.Node) {
		if n == nil {
			return
		}
		size.nodes++
		expr(n.Cond)
		for _, e := range n.Checks {
			expr(e)
		}
		for _, e := range n.Values {
			expr(e)
		}
		node(n.Yes)
		node(n.No)
	}
	node(p.Entry)
	for _, b := range p.Blocks {
		node(b.Body)
	}
	t.Logf("%s %+v", p.Function, size)
	return size
}

func TestSharedJoins(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			samples := nativeJoins(t, bits)
			var sizes []joinSize
			for _, name := range []string{"D12", "D24", "Swap", "Early", "JoinFault", "Nested"} {
				p := evalLoad(t, joinsFixture, ".", name)
				if len(p.Blocks) == 0 || p.Bits != bits {
					t.Fatalf("%s missing shared blocks or wrong target", name)
				}
				restored, model := replayModel(t, p)
				if name == "D12" || name == "D24" {
					sizes = append(sizes, measureJoins(t, p, model))
				}
				var probes strings.Builder
				for _, s := range samples {
					if s.Name == name {
						s.check(t, p, restored, &probes)
					}
				}
				checkOracleLean(t, model, probes.String())
			}
			a, b := sizes[0], sizes[1]
			if a.blocks != 12 || b.blocks != 24 || 2*b.nodes > 5*a.nodes || 2*b.instructions > 5*a.instructions || 2*b.blocks > 5*a.blocks || 2*b.jsonBytes > 5*a.jsonBytes || 2*b.leanBytes > 5*a.leanBytes {
				t.Fatalf("nonlinear growth %+v -> %+v", a, b)
			}
		})
	}
}

func (s joinSample) check(t *testing.T, p, restored *core.Program, probes *strings.Builder) {
	t.Helper()
	var args []core.Value
	var input, output string
	for _, x := range s.Args {
		args = append(args, core.Value{Word: uint64(x)})
		input += fmt.Sprintf(" (%d)", x)
	}
	fuel := 0
	switch s.Name {
	case "Swap":
		fuel = int(s.Args[2]) + 1
		oracleExample(probes, fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
		input += fmt.Sprintf(" %d", fuel)
		output = ".done"
	case "Early", "JoinFault":
		output = ".done"
	}
	if s.Panicked {
		output = ".panic"
	}
	for _, v := range s.Values {
		output += fmt.Sprintf(" (%d)", v)
	}
	oracleExample(probes, input, output)
	for _, q := range []*core.Program{p, restored} {
		if fuel > 0 {
			o, err := core.ExecuteFuel(q, args, fuel-1)
			if err != nil || o.Status != core.Exhausted {
				t.Fatalf("expected exhaustion for %+v: %+v %v", s, o, err)
			}
		}
		o, err := core.ExecuteFuel(q, args, fuel)
		if err != nil {
			t.Fatal(err)
		}
		if s.Panicked {
			if o.Status != core.Panicked || o.Cause != core.ErrDivideByZero {
				t.Fatalf("expected divide panic for %+v: %+v", s, o)
			}
			continue
		}
		if o.Status != core.Returned || len(o.Results) != len(s.Values) {
			t.Fatalf("%+v: %+v", s, o)
		}
		for i, want := range s.Values {
			if int64(o.Results[i].Word) != want {
				t.Fatalf("%+v: %+v", s, o)
			}
		}
	}
}

func TestJoinValidation(t *testing.T) {
	p := evalLoad(t, joinsFixture, ".", "D12")
	for name, mutate := range map[string]func(*core.Program){
		"edge type":       func(q *core.Program) { q.Entry.Yes.Values[0] = &core.Expr{Op: "const", Type: "bool", Value: "true"} },
		"edge arity":      func(q *core.Program) { q.Entry.No.Values = nil },
		"cycle":           func(q *core.Program) { q.Blocks[1].Body.Yes.Target = 2 },
		"no target":       func(q *core.Program) { q.Entry.Yes.Target = 0 },
		"unused block":    func(q *core.Program) { q.Blocks = append(q.Blocks, q.Blocks[0]) },
		"parameter index": func(q *core.Program) { q.Blocks[0].Body.Values[0].ID = 1 },
		"entry scope":     func(q *core.Program) { q.Entry.Yes.Values[0] = q.Blocks[0].Body.Values[0] },
	} {
		t.Run(name, func(t *testing.T) {
			q, _ := replayModel(t, p)
			mutate(q)
			if core.Validate(q) == nil {
				t.Fatal("accepted malformed join")
			}
		})
	}
	// A same-typed edit is a different, valid program. It must be detected
	// by the source oracle even though the two backends can still agree.
	p.Entry.Yes.Values[0].Value = "0"
	got, err := core.EvalFuel(p, []core.Value{{}}, 0)
	if err != nil || len(got) != 1 || got[0].Word != 0 || int(got[0].Word) == joins.D12(0) {
		t.Fatalf("wrong edge not observed: %v %v", got, err)
	}
	q := evalLoad(t, joinsFixture, ".", "Early")
	var divs int
	for _, site := range core.Obligations(q) {
		if strings.Contains(site.Goal, "divide-by-zero") {
			divs++
		}
	}
	if divs != 2 {
		t.Fatalf("expected one divisor on the incoming edge and one inside the block, got %d", divs)
	}
	q.Blocks[0].Body.No.Checks = nil
	if core.Validate(q) == nil {
		t.Fatal("discarded dominating divisor check")
	}
}
