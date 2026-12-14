package core_test

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestNestedLoopBoundaries(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	const source = `package probe

// No comparator, different initial values and an ascending inner index.
func Count(xs []uint64) {
 for i := 0; i < len(xs); i++ {
  for j := 0; j <= i; j++ { xs[j]++ }
 }
}

func LiveIn(xs []uint64) {
 for i := 1; i < len(xs); i++ {
  k := i-1
  for j := i; j > 0; j-- { xs[j] = xs[k] }
 }
}

func Siblings(xs []uint64) {
 for i:=0; i<len(xs); i++ { xs[i]++ }
 for j:=0; j<len(xs); j++ { xs[j]++ }
}

func NonDominating(xs []uint64) {
 if len(xs) > 1 {
  for i:=0; i<len(xs); i++ { xs[i]++ }
 }
 for j:=0; j<len(xs); j++ { xs[j]++ }
}

func Reslice(xs []uint64) {
 for i:=1; i<len(xs); i++ {
  for j:=i; j>0; j-- { t:=xs[j:]; t[0]=xs[j-1] }
 }
}

func ExtraPhi(xs []uint64) {
 for i:=1; i<len(xs); i++ {
  for j,k:=i,0; j>0; j,k=j-1,k+1 { xs[j]=xs[k] }
 }
}

func readsSlice(xs []uint64) bool { return xs[0] == 0 }
func Borrow(xs []uint64) {
 for i:=0; i<len(xs); i++ {
  for j:=0; j<i && readsSlice(xs); j++ { xs[j]++ }
 }
}
`
	for file, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": source} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p := evalLoad(t, dir, ".", "Count")
	got, err := core.Eval(p, []core.Value{{Slice: []uint64{1, 2, 3, 4}}})
	if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, []uint64{5, 5, 5, 5}) {
		t.Fatalf("nested count: %v %v", got, err)
	}
	if _, err := core.Render(p, "auto"); err != nil {
		t.Fatal(err)
	}
	if _, err := core.Render(p, "insertion"); err == nil {
		t.Fatal("accepted a comparator-free program with the insertion contract")
	}
	t.Run("Siblings", func(t *testing.T) {
		p := evalLoad(t, dir, ".", "Siblings")
		got, err := core.Eval(p, []core.Value{{Slice: []uint64{1, 2, 3}}})
		if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, []uint64{3, 4, 5}) {
			t.Fatalf("sequential loops: %v %v", got, err)
		}
	})
	t.Run("NonDominating", func(t *testing.T) {
		_, err := core.Load(dir, ".", "NonDominating")
		if err == nil || !strings.Contains(err.Error(), "writable loops must be nested or sequential") {
			t.Fatalf("expected non-dominating loop rejection, got %v", err)
		}
	})
	for _, name := range []string{"LiveIn", "Reslice", "ExtraPhi", "Borrow"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Errorf("unexpectedly loaded %s", name)
		}
	}
}
