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

	"github.com/nickethier/vergo/examples/reservation"
	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestMachineHistories(t *testing.T) {
	names := []string{"State.Reserve", "State.Commit", "State.Release", "State.Cancel"}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			roots, err := core.LoadRoots("../../examples/reservation", ".", names)
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range roots {
				core.ClearInputNames(p)
			}
			model, err := core.RenderMachine(roots)
			if err != nil {
				t.Fatal(err)
			}
			max := uint(math.MaxUint)
			if arch == "386" {
				max = math.MaxUint32
			}
			encode := func(s reservation.State) core.Value {
				return fields(uint64(s.Capacity), uint64(s.Free), uint64(s.Held), uint64(s.Used))
			}
			var probes strings.Builder
			for _, cap := range []uint{0, 7, max} {
				s := reservation.State{Capacity: cap, Free: cap}
				value := encode(s)
				for _, event := range []struct {
					op int
					n  uint
				}{
					{0, 0}, {0, 5}, {1, 3}, {2, 4}, {2, 1}, {3, 0}, {1, 1}, {2, 2}, {0, max}, {1, max}, {2, max}, {0, cap}, {3, 0},
				} {
					op, n := event.op, event.n
					prev := s
					var accepted bool
					switch op {
					case 0:
						s, accepted = s.Reserve(n)
					case 1:
						s, accepted = s.Commit(n)
					case 2:
						s, accepted = s.Release(n)
					case 3:
						s = s.Cancel()
					}
					args := []core.Value{value}
					want := []core.Value{encode(s)}
					ctor := ".on_" + strings.TrimPrefix(names[op], "State.")
					flag := "none"
					if op != 3 {
						args = append(args, core.Value{Word: uint64(n)})
						want = append(want, core.Value{Word: bitWord(accepted)})
						ctor += fmt.Sprintf(" %d", n)
						flag = fmt.Sprintf("some %t", accepted)
					}
					got, err := core.Eval(roots[op], args)
					if err != nil || !reflect.DeepEqual(got, want) {
						t.Fatalf("%v %s: got %v %v, want %v", prev, ctor, got, err, want)
					}
					value = got[0]
					fmt.Fprintf(&probes, "example : Machine.dispatch ⟨%d,%d,%d,%d⟩ (%s) = (⟨%d,%d,%d,%d⟩,%s) := by decide\n", cap, prev.Free, prev.Held, prev.Used, ctor, s.Capacity, s.Free, s.Held, s.Used, flag)
				}
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			const audit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + probes.String() + audit); err != nil {
				t.Fatalf("%v: %.500s", err, out)
			}
			// Break only the executable dispatcher, keeping all method certificates intact.
			broken := strings.Replace(model, "let r := T_Reserve.implementation s x1", "let r := T_Commit.implementation s x1", 1)
			if _, out, err := check.Run(broken + audit); err == nil || !strings.Contains(out, "error:") {
				t.Fatalf("dispatch mutation: %v %.500s", err, out)
			}
		})
	}
}

func TestMachineShapes(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	const src = `package mix
type Count struct { N uint64 }
type Rule struct { Enabled bool }
func (r Rule) Allows() bool {return r.Enabled}
func (s Count) Set(r Rule, x,y uint64) Count {if r.Allows(){s.N=x-y};return s}
func (s Count) Clear() Count {return Count{}}
func (s Count) Query() bool {return s.N>0}
func (s Count) Number() (Count,uint64) {return s,s.N}
func (s Rule) Clear() Rule {return Rule{}}
func Free(s Count) Count{return s}
`
	for file, body := range map[string]string{"go.mod": testutil.GoMod("mix"), "mix.go": src} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	roots, err := core.LoadRoots(dir, ".", []string{"Count.Set", "Count.Clear", "Count.Query", "Count.Number", "Rule.Clear", "Free"})
	if err != nil {
		t.Fatal(err)
	}
	for _, i := range []int{0, 2, 3, 4, 5} {
		if _, err := core.RenderMachine([]*core.Program{roots[0], roots[i]}); err == nil {
			t.Errorf("accepted %s", roots[i].Function)
		}
	}
	model, err := core.RenderMachine(roots[:2])
	if err != nil {
		t.Fatal(err)
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	if _, out, err := check.Run(model + `
example : Machine.step ⟨0⟩ (.on_Set ⟨true⟩ 8 5) = ⟨3⟩ := by decide
example : Machine.step ⟨7⟩ (.on_Set ⟨false⟩ 8 5) = ⟨7⟩ := by decide
theorem checked : Agreement := validated
#print axioms checked
`); err != nil {
		t.Fatalf("%v %.700s", err, out)
	}
}
