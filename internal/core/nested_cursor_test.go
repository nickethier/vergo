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

func TestNestedCursorIncomingEdges(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	const source = `package probe

func DifferentEntries(xs []uint64, a, b int) int {
 if a < 0 { xs[0]++; return a }
 j, i := b, a
 if a == 0 { goto scan }
 j--
scan:
 if i < j {
  if xs[i] == 1 {
   j--
   goto inner
  }
  i++
  goto scan
 }
inner:
 if i < j && xs[j] == 2 {
  j--
  goto inner
 }
 if i >= j { return j }
 xs[i] = xs[j]
 i++
 j--
 goto scan
}

func StaleOuterCursor(xs []uint64, a, b int) int {
 i, j := a, b
scan:
 if i < j && xs[i] != 1 {
  i++
  goto scan
 }
 for k := j; i < k; k-- { xs[k] = xs[j] }
 if i >= j { return i }
 i++
 j--
 goto scan
}
`
	for file, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": source} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}

	p := evalLoad(t, dir, ".", "DifferentEntries")
	for _, tc := range []struct {
		a, b      int
		wantIndex int
		wantSlice []uint64
	}{
		{0, 3, 1, []uint64{4, 3, 4, 5}},
		{2, 2, 1, []uint64{1, 3, 4, 5}},
		{-1, 3, -1, []uint64{2, 3, 4, 5}},
	} {
		input := []uint64{1, 3, 4, 5}
		got, err := core.Eval(p, []core.Value{{Slice: input}, {Word: uint64(tc.a)}, {Word: uint64(tc.b)}})
		if err != nil || len(got) != 2 || int64(got[0].Word) != int64(tc.wantIndex) || !slices.Equal(got[1].Slice, tc.wantSlice) {
			t.Errorf("DifferentEntries(%d, %d) = %v, %v, want (%d, %v)", tc.a, tc.b, got, err, tc.wantIndex, tc.wantSlice)
		}
	}
	if _, err := core.Load(dir, ".", "StaleOuterCursor"); err == nil || !strings.Contains(err.Error(), "too many live values at loop header") {
		t.Fatalf("expected two distinct inner live-ins to be rejected, got %v", err)
	}
}
