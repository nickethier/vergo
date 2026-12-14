package core_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestPhasedLoopInitialCursor(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	const function = `
func %s(xs []uint64, a, b int) (int, bool) {
 %s
 xs[a] = 0
 i := a+1
 for i <= limit && %sxs[i] < 5 { i++ }
 j := limit
 for i <= j && xs[j] >= 5 { j-- }
 if i > j { return j, true }
 xs[i], xs[j] = xs[j], xs[i]
 i++
 j--
 for {
  for i <= j && xs[i] < 5 { i++ }
  for i <= j && xs[j] >= 5 { j-- }
  if i > j { return j, false }
  xs[i], xs[j] = xs[j], xs[i]
  i++
  j--
 }
}
`
	var source strings.Builder
	source.WriteString("package probe\n")
	fmt.Fprintf(&source, function, "Loaded", "limit := int(xs[a])", "")
	fmt.Fprintf(&source, function, "Parameter", "limit := b", "")
	fmt.Fprintf(&source, function, "Constant", "const limit = 5", "")
	fmt.Fprintf(&source, function, "ExtraLiveIn", "limit, extra := int(xs[a]), int(xs[a+1])", "i < extra && ")
	for file, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": source.String()} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}

	for _, name := range []string{"Loaded", "Parameter", "Constant"} {
		t.Run(name, func(t *testing.T) {
			p := evalLoad(t, dir, ".", name)
			input := []uint64{5, 8, 9, 1, 2, 7, 99}
			want := []uint64{0, 2, 1, 9, 8, 7, 99}
			got, err := core.Eval(p, []core.Value{{Slice: input}, {Word: 0}, {Word: 5}})
			if err != nil || len(got) != 3 || got[0].Word != 2 || got[1].Word != 0 || !slices.Equal(got[2].Slice, want) {
				t.Fatalf("got %v, %v, want (2, false, %v)", got, err, want)
			}
		})
	}
	if _, err := core.Load(dir, ".", "ExtraLiveIn"); err == nil || !strings.Contains(err.Error(), "too many live values at loop header") {
		t.Fatalf("expected an unrepresented initial live-in to be rejected, got %v", err)
	}
}
