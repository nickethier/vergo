package core

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/testutil"
)

func writeNamesModule(t *testing.T, dir string) {
	t.Helper()
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	for path, text := range map[string]string{
		"go.mod": testutil.GoMod("example.test/names"),
		"names.go": `package names
type Pair struct{ A, B uint64 }
func Refund(paid, refunded, req uint64) bool { return refunded+req <= paid }
func Blank(_ uint64, n uint64) uint64 { return n + 1 }
func Count(s string, end byte) int { n := 0; for i := 0; i < len(s); i++ { if s[i] == end { n++ } }; return n }
func Fuel(fuel, step uint64) uint64 { for fuel > step { fuel -= step }; return fuel }
func Sum(vals []uint64) uint64 { var t uint64; for _, v := range vals { t += v }; return t }
func Find(ys []uint64, acc uint64) int { for i := range ys { if ys[i] == acc { return i } }; return -1 }
func Set(p *Pair, n uint64) { p.A = n }
func (p Pair) Less(max uint64) bool { return p.A < max && p.B < max }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
}

func checkNamesLean(t *testing.T, model string) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		return
	}
	if _, out, err := check.Run(model + "\ntheorem checked : Agreement := validated\n#print axioms checked\n"); err != nil {
		t.Fatalf("%v: %.2000s", err, out)
	}
}
