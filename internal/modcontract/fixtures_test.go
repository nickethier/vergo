package modcontract

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"math"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/modcontract/testdata/client"
	"github.com/nickethier/vergo/internal/modcontract/testdata/mutants"
	"github.com/nickethier/vergo/internal/modcontract/testdata/quota"
)

// Each row expects a Caller root for the callee's sole Requires clause.
// The path describes source guards, independently of the entry domain.
// A witness is a required replay input. All other rows need audited proofs.
// These expectations do not assert that any proof has been produced.
type fixtureCall struct {
	caller     string
	ordinal    int
	call, path string
	witness    []uint64
}

var quotaCalls = []fixtureCall{
	{"quota.CanAllocate", 0, "Remaining(limit, used)", "used <= limit", nil},
	{"quota.Allocate", 0, "Remaining(limit, used)", "used <= limit", nil},
	{"quota.Allocate", 1, "Remaining(limit, used+requested)", "used <= limit && requested <= remaining", nil},
	{"quota.Left", 0, "Remaining(limit, used)", "true", nil},
	{"client.Available", 0, "quota.Remaining(limit, used)", "true", []uint64{0, 1}},
	{"client.Guarded", 0, "quota.Left(limit, used)", "used <= limit", nil},
	{"mutants.Reversed", 0, "quota.Remaining(limit, used)", "true", []uint64{0, 1}},
	{"mutants.Discard", 0, "quota.Remaining(limit, used)", "true", []uint64{0, 1}},
	{"mutants.Swapped", 0, "quota.Remaining(used, limit)", "used <= limit", []uint64{1, 0}},
}

// Pin lexical call occurrences directly against the source. This small
// fixture has no nested calls. MC3 will check the SSA inventory separately.
func TestQuotaFixtureSites(t *testing.T) {
	fs := token.NewFileSet()
	type occurrence struct {
		caller  string
		ordinal int
	}
	got, want := map[occurrence]string{}, map[occurrence]string{}
	for _, site := range quotaCalls {
		key := occurrence{site.caller, site.ordinal}
		if _, dup := want[key]; dup {
			t.Fatalf("duplicate site %v", key)
		}
		want[key] = site.call
	}
	for _, file := range []string{"quota/quota.go", "client/client.go", "mutants/mutations.go"} {
		f, err := parser.ParseFile(fs, "testdata/"+file, nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range f.Decls {
			fn, ok := d.(*ast.FuncDecl)
			if !ok {
				continue
			}
			i := 0
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				if call, ok := n.(*ast.CallExpr); ok {
					var buf bytes.Buffer
					if err := format.Node(&buf, fs, call); err != nil {
						t.Fatal(err)
					}
					got[occurrence{f.Name.Name + "." + fn.Name.Name, i}] = buf.String()
					i++
				}
				return true
			})
		}
	}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("got %v, want %v", got, want)
	}
}

func TestQuotaFixtureExecution(t *testing.T) {
	for _, tc := range []struct {
		limit, used, requested, left, after uint64
		allowed                             bool
	}{
		{10, 3, 4, 7, 3, true}, {10, 3, 8, 7, 0, false}, {0, 1, 0, 0, 0, false},
		{math.MaxUint64, math.MaxUint64 - 1, 1, 1, 0, true},
		{math.MaxUint64, math.MaxUint64, 1, 0, 0, false},
	} {
		t.Run(fmt.Sprint(tc), func(t *testing.T) {
			if got := client.Guarded(tc.limit, tc.used); got != tc.left {
				t.Errorf("Guarded = %d, want %d", got, tc.left)
			}
			if got := quota.CanAllocate(tc.limit, tc.used, tc.requested); got != tc.allowed {
				t.Errorf("CanAllocate = %t, want %t", got, tc.allowed)
			}
			if got := quota.Allocate(tc.limit, tc.used, tc.requested); got != tc.after {
				t.Errorf("Allocate = %d, want %d", got, tc.after)
			}
		})
	}
	for _, s := range quotaCalls {
		if s.witness == nil {
			continue
		}
		l, u := s.witness[0], s.witness[1]
		var ok bool
		switch s.caller {
		case "client.Available":
			ok = client.Available(l, u) == math.MaxUint64
		case "mutants.Reversed":
			ok = !mutants.Reversed(l, u)
		case "mutants.Discard":
			ok = mutants.Discard(l, u) == l
		case "mutants.Swapped":
			ok = mutants.Swapped(l, u) == math.MaxUint64
		}
		if !ok {
			t.Errorf("unexpected native behavior for %s at %v", s.caller, s.witness)
		}
	}
}
