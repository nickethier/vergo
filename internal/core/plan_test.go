package core_test

import (
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestSignedPlanPreservesMixedHelperABI(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for path, text := range map[string]string{
		"go.mod": testutil.GoMod("challenge"),
		"f.go": `package challenge
func NoInput() bool { return signed(-3) }
func signed(n int) bool { return n < 0 }
func u32(n uint64) bool {return uint32(n)==1}
func ExistingHomogeneous(n int) int {if signed(n) && u32(1) {return 2}; return 3}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	model, abi, err := core.RenderWithInterface(evalLoad(t, dir, ".", "ExistingHomogeneous"), "auto")
	if err != nil {
		t.Fatal(err)
	}
	// Baseline output captured before adding the signed predicate interface.
	const baseline = "ed0977baf3f794a6033fc974f2f1c6bbf0264b4bd9fba399f0a3cd7f5ddf282a"
	if digest := fmt.Sprintf("%x", sha256.Sum256([]byte(model))); digest != baseline {
		t.Fatalf("legacy model digest %s, want %s", digest, baseline)
	}
	if abi.Binders[0].Value.LeanType != "Int" || abi.Callees[1].Binders[0].Value.LeanType != "Nat" {
		t.Fatalf("legacy mixed ABI: %+v", abi)
	}
	_, abi, err = core.RenderWithInterface(evalLoad(t, dir, ".", "NoInput"), "auto")
	if err != nil {
		t.Fatal(err)
	}
	if abi.LeanResult != "Bool" || abi.Callees[0].Binders[0].Value.LeanType != "Int" {
		t.Fatalf("signed helper ABI: %+v", abi)
	}
}

// The Step adapter encodes both the absent-index sentinel and Boolean
// answers as Int. Neither can be inferred from the input binder types.
func TestScanResultDomains(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, tc := range []struct{ fn, kind string }{{"Index", "index"}, {"Equal", "equal"}} {
				p := evalLoad(t, ".", "slices", tc.fn)
				_, abi, err := core.RenderWithInterface(p, tc.kind)
				if err != nil {
					t.Fatal(err)
				}
				if abi.Adapter != "scan-step" || abi.LeanResult != "Step" || len(abi.Results) != 1 || !abi.MayExhaust {
					t.Fatalf("%s: %+v", tc.fn, abi)
				}
				result := abi.Results[0]
				if result.LeanType != "Int" {
					t.Fatal(result)
				}
				if tc.fn == "Index" {
					if result.Min != fmt.Sprint(-(int64(1)<<(p.Bits-1))) || !result.Signed || result.Width != p.Bits {
						t.Fatal(result)
					}
				} else if result.GoType != "bool" || result.Min != "0" || result.Max != "1" {
					t.Fatal(result)
				}
			}
		})
	}
}
