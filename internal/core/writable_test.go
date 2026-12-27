package core_test

import (
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestWritableReverse(t *testing.T) {
	p, err := core.Load(".", "slices", "Reverse")
	if err != nil {
		t.Fatal(err)
	}
	if !p.Writable || !slices.Equal(p.Inputs, []string{"[]uint64"}) || !slices.Equal(p.Results, p.Inputs) || !slices.Equal(p.Slots, []string{"int", "int", "[]uint64"}) || len(p.Callees) != 0 {
		t.Fatalf("unexpected writable IR signature: %+v", p)
	}
	for _, input := range [][]uint64{nil, {}, {0}, {0, ^uint64(0)}, {4, 9, 4, 6, 7}, {1, 4, 2, 9, 6, 8}} {
		want := slices.Clone(input)
		slices.Reverse(want)
		orig := slices.Clone(input)
		got, err := core.Eval(p, []core.Value{{Slice: input}})
		if err != nil || !slices.Equal(got[0].Slice, want) || (got[0].Slice == nil) != (want == nil) {
			t.Fatalf("Reverse(%v) = %v, %v, want %v", input, got, err, want)
		}
		if len(input) > 0 {
			got[0].Slice[0]++
		}
		if !slices.Equal(input, orig) {
			t.Fatalf("evaluation shared output storage with input %v", orig)
		}
	}
}

func TestWritableEffects(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	const code = `package probe
func Sequential(s []uint64) {
  for i,j:=0,len(s)-1; i<j; i,j=i+1,j-1 {
    s[i] = s[j]
    s[j] = s[i]
  }
}

func Delayed(s []uint64) {
  for i,j:=0,len(s)-1; i<=j; i,j=i+1,j-1 {
    p := &s[i]
    s[i] = 2
    s[j] = *p + 1
  }
}
func Invalid(s []uint64) {
  for i:=0; i<len(s); i++ { s[i] = 1; s[i+1] = 2 }
}
func Aliased(s []uint64) {
  for i:=0; i<len(s); i++ { t:=s[i:]; t[0]=1 }
}
func Helper(s []uint64) {
  for i:=0; i<len(s); i++ { s[i]=1 }
}
func Calls(s []uint64) {
  for i:=0; i<len(s); i++ { Helper(s) }
}
func WrongSlice(s, t []uint64) int {
  for i:=0; i<len(s); i++ { Helper(t) }
  return len(s)
}
func Increment(s []uint64) {
  for i:=0; i<len(s); i++ { s[i]++ }
}
func TwoCalls(s []uint64) {
  for i:=0; i<len(s); i++ {
    Helper(s)
    if i > 0 { Increment(s) }
  }
}
func Self(s []uint64) {
  for i:=0; i<len(s); i++ { Self(s) }
}
func MutualA(s []uint64) {
  for i:=0; i<len(s); i++ { MutualB(s) }
}
func MutualB(s []uint64) {
  for i:=0; i<len(s); i++ { MutualA(s) }
}
func SignedDivisor(s []uint64, d int) {
  for i:=0; i<len(s); i++ { s[i/d]=1 }
}
func TwoInputs(s, t []uint64) {
  for i:=0; i<len(s); i++ { s[i]=t[i] }
}
func NoLoop(s []uint64) { s[0] = 1 }
`
	for path, contents := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": code} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(contents), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, tc := range []struct {
		name string
		want []uint64
		err  error
	}{
		{"Sequential", []uint64{9, 9}, nil},
		{"NoLoop", []uint64{1, 9}, nil},
		{"Delayed", []uint64{2, 3}, nil},
		{"Calls", []uint64{1, 1}, nil},
		{"TwoCalls", []uint64{2, 2}, nil},
		{"Self", nil, core.ErrFuel},
		{"Invalid", nil, core.ErrInvalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := core.Load(dir, ".", tc.name)
			if err != nil {
				t.Fatal(err)
			}
			if tc.name == "NoLoop" || tc.name == "Delayed" || tc.name == "TwoCalls" {
				if _, err := core.Render(p, "auto"); err != nil {
					t.Fatal(err)
				}
			}
			input := []uint64{5, 9}
			got, err := core.Eval(p, []core.Value{{Slice: input}})
			if !errors.Is(err, tc.err) || tc.err == nil && !slices.Equal(got[0].Slice, tc.want) {
				t.Fatalf("got %v, %v, want %v, %v", got, err, tc.want, tc.err)
			}
			if !slices.Equal(input, []uint64{5, 9}) {
				t.Fatalf("mutation escaped evaluation: %v", input)
			}
		})
	}
	for _, tc := range []struct{ name, want string }{
		{"WrongSlice", "writable callee must borrow the caller's first parameter"},
		{"MutualA", "recursive or excessively deep call"},
		{"SignedDivisor", "signed division needs a nonzero constant divisor"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := core.Load(dir, ".", tc.name)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("expected %q, got %v", tc.want, err)
			}
		})
	}
	for _, name := range []string{"Aliased", "TwoInputs"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Fatalf("accepted %s", name)
		}
	}
}

func TestWritableInvalidSelfCall(t *testing.T) {
	for _, tc := range []struct {
		name            string
		recursive, loop bool
		want            string
	}{
		{"acyclic recursive marker", true, false, "recursive call without fuel"},
		{"acyclic self call", false, false, "callee"},
		{"unmarked loop self call", false, true, "callee"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			xs := &core.Expr{Op: "arg", Type: "[]uint64"}
			self := &core.Expr{Op: "call", Type: "[]uint64", ID: -1, Args: []*core.Expr{xs}}
			ret := &core.Node{Kind: "return", Values: []*core.Expr{self}, Checks: []*core.Expr{self}}
			p := &core.Program{Version: 1, Bits: 64, Writable: true, Recursive: tc.recursive,
				Inputs: []string{"[]uint64"}, Results: []string{"[]uint64"}, Entry: ret}
			if tc.loop {
				p.Slots = []string{"int", "[]uint64"}
				p.Entry = &core.Node{Kind: "next", Values: []*core.Expr{{Op: "const", Type: "int", Value: "0"}, xs}}
				p.Step = ret
			}
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}

func TestWritableStoreValidation(t *testing.T) {
	p, err := core.Load(".", "slices", "Reverse")
	if err != nil {
		t.Fatal(err)
	}
	var stores []*core.Expr
	for _, e := range p.Step.Yes.Checks {
		if e.Op == "store" {
			stores = append(stores, e)
		}
	}
	if len(stores) != 2 || stores[1].Args[0] != stores[0] {
		t.Fatal("stores must advance consecutive memory versions")
	}
	for _, e := range stores {
		if value := e.Args[2]; value.Op != "read" || value.Args[0] != stores[0].Args[0] {
			t.Fatal("swap operands must read the original memory version")
		}
	}
	index := stores[0].Args[1]
	stores[0].Args[1] = &core.Expr{Op: "const", Type: "uint64", Value: "0"}
	if err := core.Validate(p); err == nil {
		t.Fatal("accepted a store with an unsigned index")
	}
	stores[0].Args[1] = index
	p.Writable = false
	if err := core.Validate(p); err == nil {
		t.Fatal("accepted a store in read-only IR")
	}
}
