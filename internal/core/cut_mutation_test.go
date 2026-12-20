package core

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa/ssautil"
)

// Change the actual forwarding calls in memory, before SSA construction.
// Correctly translating the opposite cut still satisfies Agreement.
func TestCutSourceMutations(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			cfg := packageConfig(".")
			cfg.Mode = packages.LoadAllSyntax
			cfg.ParseFile = func(fs *token.FileSet, file string, src []byte) (*ast.File, error) {
				if filepath.Base(file) == "strings.go" && filepath.Base(filepath.Dir(file)) == "strings" {
					for _, pair := range [][2]string{{"CutPrefix(s, prefix)", "CutSuffix(s, prefix)"}, {"CutSuffix(s, suffix)", "CutPrefix(s, suffix)"}} {
						old := []byte("return stringslite." + pair[0])
						if bytes.Count(src, old) != 1 {
							return nil, fmt.Errorf("expected one %s", old)
						}
						src = bytes.Replace(src, old, []byte("return stringslite."+pair[1]), 1)
					}
				}
				return parser.ParseFile(fs, file, src, parser.ParseComments)
			}
			ps, err := packages.Load(&cfg, "strings")
			if err != nil || len(ps) != 1 || ps[0].IllTyped {
				t.Fatalf("load mutant: %v %v", ps, err)
			}
			_, pkgs := ssautil.AllPackages(ps, 0)
			pkgs[0].Build()
			for _, name := range []string{"CutPrefix", "CutSuffix"} {
				p, err := lowerRoot(pkgs[0].Func(name), ps[0].TypesSizes)
				if err != nil {
					t.Fatal(err)
				}
				result, err := Eval(p, []Value{{Slice: []uint64{97, 98}}, {Slice: []uint64{97}}})
				if err != nil || len(result) != 2 || (result[1].Word == 1) != (name == "CutSuffix") {
					t.Fatal(name, result, err)
				}
				if _, err := exec.LookPath("lean"); err != nil {
					continue
				}
				model, err := Render(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				want := "([98], true)"
				if name == "CutSuffix" {
					want = "([97,98], false)"
				}
				audit := fmt.Sprintf("\ntheorem checked : Agreement ∧ implementation [97,98] [97] ≠ .done %s := ⟨validated, by decide⟩\n#print axioms checked\n", want)
				if _, out, err := check.Run(model + audit); err != nil {
					t.Fatalf("%s: %v %.900s", name, err, out)
				}
			}
		})
	}
}
