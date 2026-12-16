package core_test

import (
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

// The fixtures deliberately mix operations from the formerly distinct
// frontends. Names, arities and control flow differ from the library bodies.
func TestStructuredLowering(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	const body = `package probe
 import "cmp"

 func Range[T comparable](xs []T, k T) int {
  for n := range xs { if xs[n] == k { return n } }
  return -1
 }
 func Counted(s []uint64, x uint64) int {
  for i:=0; i<len(s); i++ { if x==s[i] {return i} }
  return -1
 }
 func Adjust(x,y uint64) uint64 { return (x + y) ^ (x >> 2) }
 func Fold(s []uint64, k uint64) (uint64,bool) {
  var a,b uint64
  for i:=range s {
   if cmp.Less(s[i],k) {a,b=b,Adjust(a,s[i])} else {a,b=b,a}
  }
  return a,a==b
 }
 func Wrapper(x,y uint64) bool { return cmp.Less(y,x) || cmp.Less(x,y) }
 func Previous(n int) int {
  i := -1
  for i < n { if i == 2 {return i}; i++ }
  return i
 }
 func Discard(x uint64,n int) bool { _=x<<n; return true }
 func Write(xs []uint64) uint64 { xs[0]=1; return 2 }
 func Recursive(i int) int { return Recursive(i+1) }
 func Indirect(x int,f func(int)int) int {return f(x)}
 func Other(x uint64) bool { return cmp.Less(uint8(x), uint8(3)) }
 func Nested(n uint8) uint8 {
  var k uint8
  for i:=uint8(0);i<n;i++ {for j:=uint8(0);j<i;j++ {k++}}
  return k
 }
 `
	for path, s := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": body} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	load := func(name string) *core.Program {
		t.Helper()
		p, err := core.Load(dir, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		return p
	}
	r, c := load("Range"), load("Counted")
	if !reflect.DeepEqual(r.Entry, c.Entry) || !reflect.DeepEqual(r.Step, c.Step) {
		t.Fatal("range counter and unit-stride counted loop differ")
	}
	p := load("Fold")
	// Fold has two results outside the legacy scan ABI. The typed loop
	// carries both accumulators, the range index and the cached length.
	if !slices.Equal(p.Slots, []string{"uint64", "uint64", "int", "int"}) || !slices.Equal(p.Results, []string{"uint64", "bool"}) {
		t.Fatalf("slots %v, results %v", p.Slots, p.Results)
	}
	if len(p.Callees) != 2 || p.Callees[0].Package != "cmp" || p.Callees[0].Function != "Less" || p.Callees[1].Package != "probe" || p.Callees[1].Function != "Adjust" {
		t.Fatal("unexpected callees")
	}
	if len(p.Callees[0].Callees) != 1 || p.Callees[0].Callees[0].Function != "isNaN" {
		t.Fatal("lost nested helper")
	}
	call := load("Wrapper")
	if len(call.Callees) != 1 || call.Entry.Cond.Args[0].ID != 1 || call.Entry.Cond.Args[1].ID != 0 {
		t.Fatal("did not preserve argument order or reuse a direct callee")
	}
	if got := load("Previous").Entry.Values[0].Value; got != "-1" {
		t.Fatal("observable previous index incorrectly normalized")
	}
	if checks := load("Discard").Entry.Checks; len(checks) != 1 || checks[0].Op != "<<" {
		t.Fatal("discarded a potentially panicking shift")
	}
	write := load("Write")
	if !write.Writable || !slices.Equal(write.Results, []string{"uint64", "[]uint64"}) {
		t.Fatalf("lost slice state after write: writable=%v results=%v", write.Writable, write.Results)
	}
	nested := load("Nested")
	// Three outer iterations and 0+1+2 inner iterations, with four exit tests.
	checkLoopBudget(t, nested, 10, fields(3).Fields, 3)
	if got := load("Other").Callees[0].TypeArgs; !slices.Equal(got, []string{"uint8"}) {
		t.Fatal(got)
	}
	for _, name := range []string{"Recursive", "Indirect", "Missing"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Fatalf("accepted %s", name)
		}
	}
}
