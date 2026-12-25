package core_test

import (
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/examples/records"
	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func fields(v ...uint64) core.Value {
	out := core.Value{Fields: make([]core.Value, len(v))}
	for i, x := range v {
		out.Fields[i].Word = x
	}
	return out
}

func TestStateStepNative(t *testing.T) {
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, "../../examples/records", ".", "State.Step")
			if p.Function != "State.Step" || len(p.Records) != 2 || len(p.Callees) != 1 || p.Callees[0].Function != "Policy.Allows" {
				t.Fatal("lost receiver identity")
			}
			for _, frozen := range []bool{false, true} {
				for _, enabled := range []bool{false, true} {
					for _, cost := range []uint64{0, 1, 5, 6, 7, math.MaxUint64} {
						for _, limit := range []uint64{0, 5, 10, math.MaxUint64} {
							s := records.State{Remaining: 6, Accepted: 4, Frozen: frozen}
							want := s.Step(records.Policy{Enabled: enabled, Limit: limit}, cost)
							input := fields(6, 4, bitWord(frozen))
							got, err := core.Eval(p, []core.Value{input, fields(limit, bitWord(enabled)), {Word: cost}})
							if err != nil || !reflect.DeepEqual(got, []core.Value{fields(want.Remaining, uint64(want.Accepted), bitWord(want.Frozen))}) || !reflect.DeepEqual(input, fields(6, 4, bitWord(frozen))) {
								t.Fatalf("state=%v enabled=%t cost=%d limit=%d: %v %v", s, enabled, cost, limit, got, err)
							}
						}
					}
				}
			}
			for _, input := range []core.Value{fields(1, 2), fields(1, 2, 2), fields(1, 2, 0, 0)} {
				if _, err := core.Eval(p, []core.Value{input, fields(1, 1), {}}); err == nil {
					t.Fatal("malformed state accepted")
				}
			}
			child := p.Callees[0]
			child.Records[child.Inputs[0]].Fields[0].Name = "Other"
			if core.Validate(p) == nil {
				t.Fatal("accepted conflicting record schemas")
			}
		})
	}
}

func recordFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, src := range map[string]string{
		"go.mod": testutil.GoMod("probe"),
		"other/state.go": `package other
type State struct { Ready bool }
func (s State) Step() State {s.Ready=!s.Ready;return s}
`,
		"state.go": `package probe
import "probe/other"
type Mode uint8
type State struct { N uint; I int; Mode Mode; match bool; Δ uint64; Data []uint64 }
func (s State) Tick(delta int) State {
 s.N++; s.I+=delta; s.Mode++; s.match=!s.match; s.Δ+=2; return s
}
func (s State) Pair(q other.State) (State,other.State) {return s.Tick(1),q.Step()}
func (s State) Cast() State { s.N=uint(s.I); s.I=int(s.N); s.Mode=Mode(s.N); return s }
func (s State) Clear() State {return State{}}
func (s State) Swap() (State,State) { old:=s; s.I,s.Mode=int(s.Mode),Mode(s.I); return old,s }
func (s State) Size() int {return len(s.Data)}
type Blank struct { _ uint64; N uint64; _ bool }
func BlankValue(n uint64) Blank { return Blank{42,n,true} }
type Empty struct{}
func EmptyValue() Empty {return Empty{}}
func Literal(x bool) struct{ mk bool } {return struct{mk bool}{x}}
type Local struct { X uint64 }
func (s Local) Step() Local {s.X++;return s}
func (s Local) Scale(f uint64) Local {s.X*=f; return s}
func (s Local) Use(t Local) bool {return s.Step()==t}
func (s *Local) Advance() Local {old:=*s;s.X++;return old}
func (s Local) Escape() *uint64 {return &s.X}
func (s Local) Loop() Local {return s.Loop()}
func (s Local) Indirect() Local { fn:=s.Step;return fn() }
func PointerCall(s *Local) Local {return s.Advance()}
type AA struct { Z Local; _ Local }
func Nested(s AA) (AA, bool) { return AA{}, s == AA{Local{7}, Local{9}} }
func Unsupported(s struct{Memo [][]string}) int {return len(s.Memo)}
`,
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestRecordBoundaries(t *testing.T) {
	dir := recordFixture(t)
	for _, fn := range []string{"Local.Escape", "Local.Loop", "Local.Indirect", "PointerCall", "Unsupported", "State.Missing", "Step"} {
		if _, err := core.Load(dir, ".", fn); err == nil {
			t.Errorf("accepted %s", fn)
		}
	}
}

func TestRecordModels(t *testing.T) {
	dir := recordFixture(t)
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			// The explicit value has the receiver type too. Only the last slot
			// represents the post-state.
			writer := evalLoad(t, dir, ".", "Local.Advance")
			got, err := core.Eval(writer, []core.Value{fields(7)})
			if err != nil || !reflect.DeepEqual(got, []core.Value{fields(7), fields(8)}) {
				t.Fatalf("record result and final receiver: %+v, %v", got, err)
			}
			p := evalLoad(t, dir, ".", "State.Tick")
			max := uint64(math.MaxUint64)
			if arch == "386" {
				max = math.MaxUint32
			}
			imax := max >> 1
			imin := ^imax
			in := fields(max, imax, 255, 0, math.MaxUint64)
			in.Fields = append(in.Fields, core.Value{Slice: []uint64{9}})
			want := fields(0, imin, 0, 1, 1)
			want.Fields = append(want.Fields, core.Value{Slice: []uint64{9}})
			got, err = core.Eval(p, []core.Value{in, {Word: 1}})
			if err != nil || !reflect.DeepEqual(got, []core.Value{want}) {
				t.Fatalf("boundary replay: %v %v", got, err)
			}
			for _, bad := range []core.Value{fields(0, 0, 256, 0, 0, 0), fields(0, 0, 0, 0, 0, 1)} {
				if _, err := core.Eval(p, []core.Value{bad, {Word: 1}}); err == nil {
					t.Fatalf("accepted %v", bad)
				}
			}
			nested := evalLoad(t, dir, ".", "Nested")
			good := core.Value{Fields: []core.Value{fields(7), fields(0)}}
			zero := core.Value{Fields: []core.Value{fields(0), fields(0)}}
			got, err = core.Eval(nested, []core.Value{good})
			if err != nil || !reflect.DeepEqual(got, []core.Value{zero, {Word: 1}}) {
				t.Fatalf("nested zero and equality: %v %v", got, err)
			}
			bad := core.Value{Fields: []core.Value{fields(7), fields(1)}}
			if _, err := core.Eval(nested, []core.Value{bad}); err == nil {
				t.Fatalf("accepted nonzero blank field: %v", bad)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			probes := map[string]string{
				"State.Tick":  fmt.Sprintf("⟨%d,%d,255,false,%d,[9]⟩ 1 = ⟨0,(%d),0,true,1,[9]⟩", max, imax, uint64(math.MaxUint64), int64(imin)),
				"State.Cast":  fmt.Sprintf("⟨0,-1,0,false,0,[]⟩ = ⟨%d,-1,255,false,0,[]⟩", max),
				"State.Pair":  "⟨0,1,2,true,4,[]⟩ ⟨true⟩ = (⟨1,2,3,false,6,[]⟩, ⟨false⟩)",
				"State.Swap":  "⟨0,258,3,false,0,[]⟩ = (⟨0,258,3,false,0,[]⟩, ⟨0,3,2,false,0,[]⟩)",
				"State.Size":  "⟨0,0,0,false,0,[1,2]⟩ = 2",
				"State.Clear": "⟨9,1,1,true,2,[2]⟩ = ⟨0,0,0,false,0,[]⟩",
				"BlankValue":  "7 = ⟨0,7,false⟩",
				"EmptyValue":  "= ⟨⟩",
				"Literal":     "true = ⟨true⟩",
				"Local.Use":   "⟨4⟩ ⟨5⟩ = true",
				"Local.Scale": "⟨9223372036854775809⟩ 2 = ⟨2⟩",
				"Nested":      "⟨⟨7⟩,⟨0⟩⟩ = (⟨⟨0⟩,⟨0⟩⟩,true)",
			}
			for fn, probe := range probes {
				t.Run(fn, func(t *testing.T) {
					q := evalLoad(t, dir, ".", fn)
					model, err := core.Render(q, "auto")
					if err != nil {
						t.Fatal(err)
					}
					if fn == "State.Pair" && strings.Count(model, "structure GoRecords.") != 2 {
						t.Fatal("lost cross-package record identity")
					}
					audit := "\nexample : implementation " + probe + " := by decide\ntheorem checked : Agreement := validated\n#print axioms checked\n"
					if _, out, err := check.Run(model + audit); err != nil {
						t.Fatalf("%v\n%.900s", err, out)
					}
				})
			}
		})
	}
}
