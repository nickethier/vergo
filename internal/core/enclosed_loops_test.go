package core_test

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestEnclosedLoopsCarryOuterPhiOperand(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	// The incremented step is used only on the edge back to the outer
	// header. It must survive every inner loop without reevaluating it.
	const source = `package probe
func Run(xs []uint64, a, b int) bool {
 i := a
 for step := 0; step < 3; {
  step++
  for i < b && xs[i] == 0 {
   i++
  }
  if i == b {
   return true
  }
  for left := i-1; left >= a; left-- {
   xs[left]++
  }
  for right := i+1; right < b; right++ {
   xs[right]++
  }
  xs[i] = 0
 }
 return false
}
`
	for file, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "probe.go": source} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	p := evalLoad(t, dir, ".", "Run")
	slots := []string{"bool", "bool", "int", "int", "int", "[]uint64"}
	if !p.Writable || !slices.Equal(p.Slots, slots) || !slices.Equal(p.Results, []string{"bool", "[]uint64"}) {
		t.Fatalf("unexpected writable signature: slots %v, results %v", p.Slots, p.Results)
	}
	for _, tc := range []struct {
		name  string
		input []uint64
		flag  uint64
		want  []uint64
	}{
		{"repeated updates", []uint64{99, 0, 5, 0, 7, 88}, 0, []uint64{99, 3, 2, 1, 0, 88}},
		{"scan exit", []uint64{99, 0, 0, 0, 0, 88}, 1, []uint64{99, 0, 0, 0, 0, 88}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := core.Eval(p, []core.Value{{Slice: tc.input}, {Word: 1}, {Word: 5}})
			if err != nil || len(got) != 2 || got[0].Word != tc.flag || !slices.Equal(got[1].Slice, tc.want) {
				t.Fatalf("got %v, %v, want (%d, %v)", got, err, tc.flag, tc.want)
			}
		})
	}
}
