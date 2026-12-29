package core_test

import (
	"encoding/json"
	"fmt"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const writerFixture = "../../testdata/conformance/m28_writers"

func TestWriterOracle(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			raw := runNativeFixture(t, writerFixture, "TestNativeTransfer")
			p := evalLoad(t, writerFixture, ".", "Transfer")
			if p.Bits != bits || !p.FailureState || len(p.Callees) != 5 {
				t.Fatal("lost transfer partitions")
			}
			restored, model := replayModel(t, p)
			var probes strings.Builder
			count := 0
			for line := range strings.SplitSeq(string(raw), "\n") {
				data, ok := strings.CutPrefix(line, fmt.Sprintf("transfer/%d ", bits))
				if !ok {
					continue
				}
				count++
				var r struct {
					A, B, X, Y, Amount, Result, Left, Right uint64
					Panic                                   bool
				}
				if err := json.Unmarshal([]byte(data), &r); err != nil {
					t.Fatal(err)
				}
				args := []core.Value{{Word: r.A}, {Word: r.B}, fields(r.X), fields(r.Y), {Word: r.Amount}}
				want := core.Outcome{Status: core.Returned, PostState: []core.Value{fields(r.Left), fields(r.Right)}, Results: []core.Value{{Word: r.Result}}}
				input := fmt.Sprintf("%d %d ⟨%d⟩ ⟨%d⟩ %d", r.A, r.B, r.X, r.Y, r.Amount)
				output := fmt.Sprintf(".done (%d,⟨%d⟩,⟨%d⟩)", r.Result, r.Left, r.Right)
				if r.Panic {
					want.Status, want.Cause, want.Results = core.Panicked, core.ErrPanic, nil
					output = fmt.Sprintf(".panic (⟨%d⟩,⟨%d⟩)", r.Left, r.Right)
				}
				for _, q := range []*core.Program{p, restored} {
					if got, err := core.Execute(q, args); err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("%s: got %+v %v want %+v", input, got, err, want)
					}
				}
				oracleExample(&probes, input, output)
			}
			if count != 25 {
				t.Fatalf("%d native results", count)
			}
			if checkOracleLean(t, model, probes.String()) {
				bad := mutatePositional(t, p, "x0.«f_Balance» - x2", "x0.«f_Balance» + x2")
				if _, out, err := check.Run(bad + pageOracleAudit); err == nil || (!strings.Contains(out, "tactic 'rfl' failed") && !strings.Contains(out, "unsolved goals")) {
					t.Fatalf("mutant: %v %.1200s", err, out)
				}
			}
		})
	}
}

// A helper of a loop can take and give back a struct that has an array.
func TestArrayInHelperOfLoop(t *testing.T) {
	enterProbeModule(t, `package p
type hash struct { h [2]uint32; n int }
func (d *hash) write(p []byte) { for _, b := range p { d.h[0] += uint32(b); d.n++ } }
func Sum(p []byte) uint32 { d := &hash{}; for range 3 { d.write(p) }; return d.h[0] }
`)
	p := evalLoad(t, ".", ".", "Sum")
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.ValidScalarHelpers() {
		t.Fatalf("array boundary: %v", err)
	}
	abi.Callees[0].Results[0].Fields[0].Value.Max = "3"
	if abi.ValidScalarHelpers() {
		t.Fatal("accepted an array of another length")
	}
}

func TestWriterBoundary(t *testing.T) {
	p := evalLoad(t, writerFixture, ".", "Transfer")
	_, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || !abi.ValidScalarHelpers() {
		t.Fatalf("writer boundary: %v", err)
	}
	abi.Callees[2].Results[1].GoType = "record:other.Account"
	if abi.ValidScalarHelpers() {
		t.Fatal("accepted substituted writer result")
	}
	restored, _ := replayModel(t, p)
	// A newly fallible helper would bypass the caller's explicit fault edge.
	q := restored.Callees[4]
	x := &core.Expr{Op: "arg", Type: "uint64", ID: 2}
	q.Entry.Checks = []*core.Expr{{Op: "/", Type: "uint64", Args: []*core.Expr{x, x}}}
	if err := core.Validate(q); err != nil {
		t.Fatalf("bad test helper: %v", err)
	}
	if core.Validate(restored) == nil {
		t.Fatal("accepted fallible snapshot transformer")
	}
	// Replacing the debit by the nil slot would expose an inactive input.
	p.Entry.No.Yes.Values[0] = p.Entry.No.Yes.Values[1]
	if core.Validate(p) == nil {
		t.Fatal("accepted inactive snapshot on failure")
	}
}

func TestWriterSequence(t *testing.T) {
	enterProbeModule(t, `package probe
 type Cell struct{N uint64}
 func move(a,b *Cell,n uint64){a.N-=n; b.N+=n}
 func divide(n,d uint64)uint64{return n/d}
 func guarded(a,b *Cell)uint64{
  if a==nil || b==nil{return 0}
  move(b,b,1)
  return b.N
 }
 func round(a,b *Cell,d uint64)uint64{
  a.N++
  move(b,a,a.N)
  n:=divide(a.N,d)
  move(a,b,n)
  return b.N
 }`)
	guarded := evalLoad(t, ".", ".", "guarded")
	if _, abi, err := core.RenderWithInterface(guarded, "auto"); err != nil || !abi.ValidScalarHelpers() {
		t.Fatalf("guarded call: %v", err)
	}
	if got, err := core.Execute(guarded, []core.Value{{Word: 1}, {Word: 2}, fields(4), fields(10)}); err != nil || got.Status != core.Returned || got.Results[0].Word != 10 || !reflect.DeepEqual(got.PostState, []core.Value{fields(4), fields(10)}) {
		t.Fatalf("repeated second pointer: %+v %v", got, err)
	}
	p := evalLoad(t, ".", ".", "round")
	restored, model := replayModel(t, p)
	var probes strings.Builder
	for _, tc := range []struct {
		d           uint64
		status      core.ExecutionStatus
		left, right uint64
		output      string
	}{
		{2, core.Returned, 5, 10, ".done (10,⟨5⟩,⟨10⟩)"},
		{0, core.Panicked, 10, 5, ".panic (⟨10⟩,⟨5⟩)"},
	} {
		for _, q := range []*core.Program{p, restored} {
			got, err := core.Execute(q, []core.Value{{Word: 1}, {Word: 2}, fields(4), fields(10), {Word: tc.d}})
			if err != nil || got.Status != tc.status || !reflect.DeepEqual(got.PostState, []core.Value{fields(tc.left), fields(tc.right)}) {
				t.Fatalf("d=%d: %+v %v", tc.d, got, err)
			}
		}
		oracleExample(&probes, fmt.Sprintf("1 2 ⟨4⟩ ⟨10⟩ %d", tc.d), tc.output)
	}
	checkOracleLean(t, model, probes.String())
}
