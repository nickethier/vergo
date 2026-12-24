package core_test

import (
	"encoding/json"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestComposedHelperBoundary(t *testing.T) {
	enterProbeModule(t, `package probe
type Cell struct { N uint64 }
func step[T ~uint64](x T) T { if x==0 {return 2}; return x+1 }
func advance(x uint64) uint64 { return step(x) }
func risky(x uint64) uint64 { return 8/x }
func indirect(x uint64) uint64 { return risky(x) }
func spin(x uint64) uint64 { for x!=0 {x--}; return x }
func edit(c *Cell) uint64 { c.N++; return c.N }
func update(a,b *Cell) uint64 {
    if a==nil || b==nil {return 0}
    a.N=advance(a.N)
    return advance(b.N)
}
func loop(x uint64,n uint16) uint64 {
    for n>0 { x=advance(x);n-- }
    return x
}
func late(a,b *Cell) uint64 { a.N++; return indirect(a.N) }
func escape(a,b *Cell) uint64 { return edit(b) }
func discard(n uint16) uint64 { for n>0 {indirect(uint64(n)); n--}; return 1 }
func nested(x uint64,n uint16) uint64 { for n>0 {x=spin(x);n--}; return x }
`)
	for _, name := range []string{"late", "escape"} {
		if _, err := core.Load(".", ".", name); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
	checkLoopBudget(t, evalLoad(t, ".", ".", "nested"), 3+4+1, fields(3, 2).Fields, 0)
	for _, name := range []string{"update", "loop"} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, ".", ".", name)
			raw, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var q core.Program
			if err := json.Unmarshal(raw, &q); err != nil {
				t.Fatal(err)
			}
			if len(q.Callees) != 1 || len(q.Callees[0].Callees) != 1 || q.Callees[0].Callees[0].Function != "step" {
				t.Fatal("lost helper graph")
			}
			args := []core.Value{{}, {Word: 2}}
			if name == "update" {
				args = []core.Value{{Word: 1}, {Word: 1}, fields(0), fields(9)}
			}
			got, err := core.Execute(&q, args)
			if err != nil || got.Status != core.Returned || len(got.Results) != 1 || got.Results[0].Word != 3 {
				t.Fatalf("%+v: %v", got, err)
			}
			if name == "update" && (len(got.PostState) != 2 || got.PostState[0].Fields[0].Word != 2 || got.PostState[1].Fields[0].Word != 2) {
				t.Fatalf("lost aliased update: %+v", got)
			}
			// A standalone, valid, same-signature body with a dynamic divisor
			// must not acquire permission to fail by being hidden in a child.
			q.Callees[0].Callees[0] = evalLoad(t, ".", ".", "risky")
			err = core.Validate(&q)
			if name == "loop" {
				// An ordinary loop takes the panic over.
				for x, want := range map[uint64]core.ExecutionStatus{0: core.Panicked, 2: core.Returned} {
					args := []core.Value{{Word: x}, {Word: 2}}
					if got, err := core.Execute(&q, args); err != nil || got.Status != want {
						t.Fatalf("%d: %+v: %v", x, got, err)
					}
				}
			} else if err == nil {
				t.Fatal("accepted transitively fallible helper")
			}
		})
	}
}
