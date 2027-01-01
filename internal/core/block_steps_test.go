package core_test

import (
	"reflect"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/ordered"
)

// The unsafe.String idiom must claim the make before ordinary slice building.
// Even though the copy disappears, the reads can still panic at different sites.
func TestOrderedBlockSteps(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots("./testdata/ordered", ".", []string{"Copy", "Built", "Pair.Update", "Helper", "Closure"})
			if err != nil {
				t.Fatal(err)
			}
			type site struct {
				op           string
				line, column int
			}
			check := func(p *core.Program, want ...site) {
				t.Helper()
				var got []site
				for _, e := range p.Entry.Checks {
					at := p.CheckLocation(e)
					if at.File != "ordered.go" || at.Origin != "instruction" {
						t.Errorf("%s: %+v", p.Function, at)
					}
					got = append(got, site{e.Op, at.Line, at.Column})
				}
				if !slices.Equal(got, want) {
					t.Errorf("%s: got %v, want %v", p.Function, got, want)
				}
			}
			check(ps[0], site{"/", 7, 11}, site{"read", 10, 26}, site{"read", 11, 24}, site{"+", 11, 17})
			check(ps[1], site{"make", 23, 11}, site{"read", 24, 3}, site{"put", 24, 3}, site{"-", 25, 12}, site{"read", 25, 10})
			check(ps[2], site{"/", 18, 12})
			if e := ps[0].Entry.Values[0]; e.Op != "byte-copy" || e.Args[0].Op != "byte-copy" {
				t.Fatalf("string copy: %+v", e)
			}
			for i, tc := range []struct {
				s string
				n uint64
			}{{"", 0}, {"", 1}, {"a", 1}} {
				got, err := core.Observe(ps[0], []core.Value{stringValue(tc.s), {Word: tc.n}}, nil)
				if err != nil || got.Status != core.Panicked || len(got.Trace) != 1 || got.Trace[0].Index != i {
					t.Fatalf("first fault %d: %+v %v", i, got, err)
				}
			}
			st := ps[2].Entry.ReceiverStores
			if len(st) != 3 || st[0].Field != 0 || st[0].Value.Op != "arg" || st[1].Field != 1 || st[1].Value.Op != "/" || st[2].Field != 0 || st[2].Value.Op != "+" {
				t.Fatalf("stores: %+v", st)
			}
			for _, x := range []uint64{0, 1, 42, ^uint64(0)} {
				if x != 0 {
					pair := ordered.Pair{A: 7, B: 9}
					pair.Update(x)
					got, err := core.Eval(ps[2], []core.Value{fields(7, 9), {Word: x}})
					if err != nil || !reflect.DeepEqual(got, []core.Value{fields(pair.A, pair.B)}) {
						t.Fatalf("Update(%d): %v %v, want %v", x, got, err, pair)
					}
				}
				for i, fn := range []func(uint64) uint64{ordered.Helper, ordered.Closure} {
					p := ps[3+i]
					got, err := core.Execute(p, []core.Value{{Word: x}})
					if err != nil || got.Status != core.Returned || got.Results[0].Word != fn(x) {
						t.Fatalf("%s(%d): %+v %v", p.Function, x, got, err)
					}
				}
			}
		})
	}
}
