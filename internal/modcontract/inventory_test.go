package modcontract

import (
	"fmt"
	"os"
	"path"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

func TestInventoryQuota(t *testing.T) {
	src, err := Load(t.Context(), ".", Selection{Patterns: []string{"./testdata/client", "./testdata/quota", "./testdata/mutants"}})
	if err != nil {
		t.Fatal(err)
	}
	const pkg = "github.com/nickethier/vergo/internal/modcontract/testdata/quota"
	targets := []Target{{Package: pkg, Name: "Remaining"}, {Package: pkg, Name: "Left"}}
	inv, err := DiscoverCalls(src, targets)
	if err != nil || len(inv.Gaps) != 0 || !reflect.DeepEqual(inv.Boundaries, targets) || len(inv.Sites) != len(quotaCalls) {
		t.Fatalf("inventory %+v: %v", inv, err)
	}
	expected := map[string]string{}
	for _, row := range quotaCalls {
		expected[fmt.Sprintf("%s:%d", row.caller, row.ordinal)] = row.path
	}
	for _, site := range inv.Sites {
		key := fmt.Sprintf("%s.%s:%d", path.Base(site.Caller.Package), site.Caller.Name, site.Ordinal)
		if site.Path != expected[key] || !site.At.IsValid() {
			t.Errorf("%s: got %+v, want %q", key, site, expected[key])
		}
		delete(expected, key)
	}
	if len(expected) != 0 {
		t.Fatal(expected)
	}
}

func TestInventoryOutsideSelection(t *testing.T) {
	src, err := Load(t.Context(), ".", Selection{Patterns: []string{"./testdata/client"}})
	if err != nil {
		t.Fatal(err)
	}
	const pkg = "github.com/nickethier/vergo/internal/modcontract/testdata/quota"
	inv, err := DiscoverCalls(src, []Target{{Package: pkg, Name: "Remaining"}, {Package: pkg, Name: "Left"}})
	if err != nil || len(inv.Gaps) != 0 || len(inv.Sites) != 2 {
		t.Fatalf("inventory %+v: %v", inv, err)
	}
	for _, site := range inv.Sites {
		if path.Base(site.Caller.Package) != "client" || site.Callee.Package != pkg {
			t.Fatal(site)
		}
	}
}

func TestInventorySelectedBuild(t *testing.T) {
	dir := t.TempDir()
	for file, body := range map[string]string{
		"go.mod": testutil.GoMod("example.org/p"),
		"p.go": `package p
 func F(x uint64)bool{return x>0}
 func Same(x uint64)bool{return F(x)&&F(x)}
 func Or(x uint64)bool{return F(x)||F(x)}
 func Split(a bool,x uint64)bool{if a{return F(x)}else{return F(x)}}
 func Discard(x uint64){F(x);panic(x)}
 func Panics(x uint64)bool{return F(1/x)}
 type Q struct{}
 func(Q) M(){}
 func (Q) method(){Q{}.M(); F(1)}
 func Id[T any](v T)T{return v}
 func Use(){Id(1);Id("other")}
 type G[T any] struct{}
 func(G[T]) Act(v T){}
 func Calls(){G[int]{}.Act(0);G[string]{}.Act("");Q.M(Q{})}
 `,
		"p_test.go": "package p\nfunc FromTest(){F(0)}",
		"tag.go":    "//go:build special\n\npackage p\nfunc FromTag(){F(1)}",
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	const pkg = "example.org/p"
	ts := []Target{{Package: pkg, Name: "F"}, {Package: pkg, Name: "Id", Instance: "int"}, {Package: pkg, Name: "M", Receiver: pkg + ".Q"}, {Package: pkg, Name: "Act", Receiver: pkg + ".G[int]"}}
	for _, tests := range []bool{false, true} {
		sel := Selection{Patterns: []string{"."}, Tests: tests}
		if tests {
			sel.Tags = []string{"special"}
		}
		src, err := Load(t.Context(), dir, sel)
		if err != nil {
			t.Fatal(err)
		}
		inv, err := DiscoverCalls(src, ts)
		if err != nil || len(inv.Gaps) > 0 {
			t.Fatalf("inventory %+v: %v", inv, err)
		}
		paths := map[string][]string{}
		for _, site := range inv.Sites {
			if site.Caller.Name == "method" && site.Caller.Receiver != pkg+".Q" {
				t.Fatal(site)
			}
			paths[site.Caller.Name] = append(paths[site.Caller.Name], site.Path)
		}
		want := map[string][]string{"Same": {"true", "F(x)"}, "Or": {"true", "!(F(x))"}, "Split": {"a", "!(a)"}, "Discard": {"true"}, "Panics": {"true"}, "method": {"true", "true"}, "Use": {"true"}, "Calls": {"true", "true"}}
		if tests {
			want["FromTest"] = []string{"true"}
			want["FromTag"] = []string{"true"}
		}
		if !reflect.DeepEqual(paths, want) {
			t.Fatalf("tests %t: %+v want %+v", tests, paths, want)
		}
	}
}

func TestInventoryGaps(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/p")), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "p.go"), []byte(`package p
 func F(){}
 func Unknown(f func()){f()}
 func Later(){defer F(); go F()}
 func Dead(){return;F()}
 func Loop(){for {F()}}
 func Open[T any](v T){F()}
 func Site(){Open(1)}
 `), 0600); err != nil {
		t.Fatal(err)
	}
	src, err := Load(t.Context(), dir, Selection{Patterns: []string{"."}})
	if err != nil {
		t.Fatal(err)
	}
	target := Target{Package: "example.org/p", Name: "F"}
	inv, err := DiscoverCalls(src, []Target{target})
	if err != nil {
		t.Fatal(err)
	}
	for _, part := range []string{"indirect", "deferred", "missing", "control flow", "generic"} {
		if !strings.Contains(fmt.Sprint(inv.Gaps), part) {
			t.Errorf("missing %q gap: %+v", part, inv)
		}
	}
	concrete := false
	for _, s := range inv.Sites {
		if s.Caller.Name == "Open" && s.Caller.Instance == "int" {
			concrete = true
		}
	}
	if !concrete {
		t.Fatalf("concrete call missing: %+v", inv)
	}
	if _, err := DiscoverCalls(Source{}, []Target{target}); err == nil {
		t.Fatal("accepted empty selection")
	}
}

// A callee outside the selection can call a target that it gets as a value.
func TestEscapingTarget(t *testing.T) {
	dir := t.TempDir()
	for name, data := range map[string]string{
		"go.mod": testutil.GoMod("example.org/escape"),
		"a.go": `package escape

import "slices"

func Valid(x uint8) bool { return x < 5 }

var Default = struct{ Check func(uint8) bool }{Valid}

func Find(xs []uint8) int { return slices.IndexFunc(xs, Valid) }

func Direct(x uint8) bool { return (Valid)(x) }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	src, err := Load(t.Context(), dir, Selection{Patterns: []string{"."}})
	if err != nil {
		t.Fatal(err)
	}
	inv, err := DiscoverCalls(src, []Target{{Package: "example.org/escape", Name: "Valid"}})
	if err != nil {
		t.Fatal(err)
	}
	if len(inv.Sites) != 1 || len(inv.Gaps) != 2 || inv.Gaps[0].Reason != "target used as a value" {
		t.Fatalf("sites %v, gaps %v", inv.Sites, inv.Gaps)
	}
}
