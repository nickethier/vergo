package core_test

import (
	"fmt"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

// Two tables that differ only at the end of a long string, or in a late digit
// of a number, need a model each when they go to the same function. Before, both
// calls used the model of the first table.
func TestStaticDataKeys(t *testing.T) {
	long := strings.Repeat("x", 100)
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": testutil.GoMod("example.org/keys"),
		"keys.go": fmt.Sprintf(`package keys

var first, second = []string{%q}, []string{%q}
var low, high = []float64{1.0000000001}, []float64{1.0000000002}

func has(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

func holds(xs []float64, f float64) bool {
	for _, x := range xs {
		if x == f {
			return true
		}
	}
	return false
}

func Texts(s string) (bool, bool) { return has(first, s), has(second, s) }

func Numbers(f float64) (bool, bool) { return holds(low, f), holds(high, f) }
`, long+"1", long+"2"),
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	text := func(s string) core.Value {
		v := core.Value{Slice: []uint64{}}
		for _, b := range []byte(s) {
			v.Slice = append(v.Slice, uint64(b))
		}
		return v
	}
	for name, args := range map[string][2]core.Value{
		"Texts":   {text(long + "1"), text(long + "2")},
		"Numbers": {{Word: math.Float64bits(1.0000000001)}, {Word: math.Float64bits(1.0000000002)}},
	} {
		p := evalLoad(t, dir, ".", name)
		for i, arg := range args {
			got, err := core.ExecuteFuel(p, []core.Value{arg}, 1000)
			if err != nil || got.Status != core.Returned || len(got.Results) != 2 || got.Results[i].Word != 1 || got.Results[1-i].Word != 0 {
				t.Errorf("%s of argument %d: got %+v %v", name, i, got, err)
			}
		}
	}
}
