package core_test

import (
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func computedStoreFixture(t *testing.T) string {
	t.Helper()
	dir := sliceFixture(t)
	if err := os.Mkdir(filepath.Join(dir, "helper"), 0700); err != nil {
		t.Fatal(err)
	}
	for name, source := range map[string]string{
		"helper/math.go": `package helper
func Plus(a,b uint64) uint64 { return a+b }
func Ratio(a,b uint64) uint64 { return a/b }
`,
		"stores.go": `package probe
import "probe/helper"
func (q Queue) Bump(i int, d Ticket) Ticket {old := q[i]; q[i] += d; return old}
func Change(q []uint64,i int,d uint64) uint64 {old:=q[i]; q[i]=helper.Plus(old,d); return old}
func Discard(q Queue,i int) { _ = q[i] }
func Forward(q Queue,i int) { Discard(q,i) }
func Toggle(q Queue,i int) { q[i] ^= 1 }
func Observe(q Queue,i int,flag bool) (Ticket,bool,Ticket) { old:=q[i]; q[i]++; return old,flag,q[i] }
func Parallel(q Queue,i,j int) { q[i],q[j] = q[j]+2,q[i]+3 }
func Before(q Queue, i int, d Ticket) { q[i] /= d }
func BeforeCall(q []uint64,i int,d uint64) { q[i] = helper.Ratio(q[i],d) }
func SafeAfter(q []uint64,i int,d uint64) uint64 { q[i]++; return helper.Plus(q[i]/2,d) }
func LateDiv(q Queue,i int,d Ticket) Ticket { q[i]++; return q[i] / d }
func LateRem(q Queue,i int,d Ticket) { q[i]++; _ = q[i] % d }
func LateShift(q Queue,i int,d int8) { q[i]++; q[i] <<= d }
func LateCall(q []uint64,i int,d uint64) { q[i]++; helper.Ratio(q[i],d) }
func LateParallel(q Queue,i,j int) { q[i],q[j]=1,2 }
func LateRead(q Queue,i,j int) Ticket { q[i]++; return q[j] }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestComputedStores(t *testing.T) {
	dir := computedStoreFixture(t)
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			const max = ^uint64(0)
			for _, tc := range []struct {
				name                  string
				args, results, memory []uint64
			}{
				{"Queue.Bump", []uint64{1, 2}, []uint64{max}, []uint64{5, 1}},
				{"Change", []uint64{1, 2}, []uint64{max}, []uint64{5, 1}},
				{"Toggle", []uint64{1}, nil, []uint64{5, max - 1}},
				{"Observe", []uint64{1, 1}, []uint64{max, 1, 0}, []uint64{5, 0}},
				{"Parallel", []uint64{0, 1}, nil, []uint64{1, 8}},
				{"Parallel", []uint64{0, 0}, nil, []uint64{8, max}},
				{"Before", []uint64{0, 2}, nil, []uint64{2, max}},
				{"BeforeCall", []uint64{0, 2}, nil, []uint64{2, max}},
				{"SafeAfter", []uint64{0, 2}, []uint64{5}, []uint64{6, max}},
			} {
				t.Run(tc.name, func(t *testing.T) {
					p, err := core.Load(dir, ".", tc.name)
					if err != nil {
						t.Fatal(err)
					}
					if _, err := core.Render(p, "auto"); err != nil {
						t.Error(err)
					}
					args := []core.Value{{Slice: []uint64{5, max}}}
					for _, word := range tc.args {
						args = append(args, core.Value{Word: word})
					}
					got, err := core.Eval(p, args)
					if err != nil || len(got) != len(tc.results)+1 || !slices.Equal(got[len(tc.results)].Slice, tc.memory) || !slices.Equal(args[0].Slice, []uint64{5, max}) {
						t.Fatalf("got %v %v, expected %v and %v", got, err, tc.results, tc.memory)
					}
					for i, w := range tc.results {
						if got[i].Word != w {
							t.Errorf("result %d = %v, want %d", i, got[i], w)
						}
					}
					args[1].Word = max
					if _, err := core.Eval(p, args); !errors.Is(err, core.ErrInvalid) {
						t.Fatalf("out-of-range index: %v", err)
					}
				})
			}
		})
	}
}

func TestComputedStoreFailures(t *testing.T) {
	dir := computedStoreFixture(t)
	for _, name := range []string{"LateDiv", "LateRem", "LateShift", "LateCall", "LateParallel", "LateRead"} {
		if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), "stores.go:") || !strings.Contains(err.Error(), "after first write") {
			t.Errorf("%s: expected late failure with source location, got %v", name, err)
		}
	}
	p, err := core.Load(dir, ".", "SafeAfter")
	if err != nil {
		t.Fatal(err)
	}
	// Simulate a corrupted helper with a division hidden from its check list.
	p.Callees[0].Entry.Values[0].Op = "/"
	if core.Validate(p) == nil {
		t.Fatal("accepted an unchecked division in a helper after mutation")
	}
	for _, name := range []string{"Before", "BeforeCall"} {
		p, err := core.Load(dir, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		args := []core.Value{{Slice: []uint64{5}}, {}, {}}
		if _, err := core.Eval(p, args); !errors.Is(err, core.ErrDivideByZero) || args[0].Slice[0] != 5 {
			t.Errorf("%s: %v %v", name, args, err)
		}
		data, err := json.Marshal(p)
		if err != nil {
			t.Fatal(err)
		}
		var q core.Program
		if err := json.Unmarshal(data, &q); err != nil {
			t.Fatal(err)
		}
		if err := core.Validate(&q); err != nil {
			t.Fatal(err)
		}
		q.Entry.Checks = slices.DeleteFunc(q.Entry.Checks, func(e *core.Expr) bool { return e.Op == "call" || e.Op == "/" })
		if core.Validate(&q) == nil {
			t.Errorf("%s: accepted an unchecked store operand", name)
		}
	}
}

func TestComputedStoreTranslations(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir := computedStoreFixture(t)
	const bump = `
#guard implementation [5,18446744073709551615] 1 2 == some (18446744073709551615,[5,1])
#guard interpreted [5,18446744073709551615] 1 2 == some (18446744073709551615,[5,1])
#guard implementation [5] (-1) 2 == none
#guard interpreted [5] (-1) 2 == none
`
	for name, probes := range map[string]string{
		"Queue.Bump": bump,
		"Change":     bump,
		"Observe": `
#guard implementation [7,3] 0 true == some (7,true,8,[8,3])
#guard interpreted [7,3] 0 true == some (7,true,8,[8,3])
`,
		"BeforeCall": `
#guard implementation [7,3] 0 2 == some [3,3]
#guard interpreted [7,3] 0 2 == some [3,3]
#guard implementation [7,3] 0 0 == none
#guard interpreted [7,3] 0 0 == none
`,
	} {
		t.Run(name, func(t *testing.T) {
			p, err := core.Load(dir, ".", name)
			if err != nil {
				t.Fatal(err)
			}
			model, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if _, out, err := check.Run(model + probes + pageOracleAudit); err != nil {
				t.Fatalf("%v %.1300s", err, out)
			}
		})
	}
}

func TestReadOnlyVoidWrapper(t *testing.T) {
	p, err := core.Load(computedStoreFixture(t), ".", "Forward")
	if err != nil {
		t.Fatal(err)
	}
	if p.Writable || len(p.Results) != 0 {
		t.Fatalf("unexpected post-state: %v", p.Results)
	}
	if _, err := core.Render(p, "auto"); err != nil {
		t.Fatal(err)
	}
	if _, err := core.Eval(p, []core.Value{{}, {}}); !errors.Is(err, core.ErrInvalid) {
		t.Fatalf("discarded out-of-range read: %v", err)
	}
}
