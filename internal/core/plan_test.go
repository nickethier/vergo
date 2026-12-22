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
	p := core.ClearInputNames(evalLoad(t, dir, ".", "ExistingHomogeneous"))
	model, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	// Baseline output captured before adding the signed predicate interface.
	const baseline = "ed0977baf3f794a6033fc974f2f1c6bbf0264b4bd9fba399f0a3cd7f5ddf282a"
	legacy := core.CheckLegacyHelper(t, p, model)
	if digest := fmt.Sprintf("%x", sha256.Sum256([]byte(legacy))); digest != baseline {
		t.Fatalf("legacy model digest %s, want %s", digest, baseline)
	}
	// Nested uint32 conversion now uses the closed integer instruction.
	const migrated = "49ff41029da8799b08071b6a988ef7a5a7c77ef0d3ddf6c60ca97d36009ab895"
	if digest := fmt.Sprintf("%x", sha256.Sum256([]byte(model))); digest != migrated {
		t.Fatalf("migrated model digest %s, want %s", digest, migrated)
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

func TestCollectionPlanDomains(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for path, text := range map[string]string{
		"go.mod": testutil.GoMod("domain"),
		"f.go": `package domain
func Read(xs []uint32, i int) uint32 { return xs[i] }
func Empty(a [0]uint64) [0]uint64 { return a }
func Change(a [2]uint16, i int, v uint16) [2]uint16 { a[i] = v; return a }
func local(x byte) byte { a := [1]byte{x}; return a[0] }
func Caller(x byte) byte { return local(x) }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, path), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots(dir, ".", []string{"Read", "Empty", "Change", "Caller"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range ps {
				_, abi, err := core.RenderWithInterface(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				input := abi.Binders[0].Value
				result := abi.Results[0]
				switch p.Function {
				case "Caller":
					if len(abi.Callees) != 1 || input.LeanType != "BitVec 8" || result.LeanType != input.LeanType || abi.Callees[0].Binders[0].Value.LeanType != input.LeanType {
						t.Fatalf("inconsistent scalar boundary around a local array: %+v", abi)
					}
					continue
				case "Read":
					if input.Min != "0" || input.Max != fmt.Sprint((int64(1)<<(p.Bits-1))-1) || input.Element == nil || input.Element.Width != 32 || input.Element.LeanType != result.LeanType || !abi.MayPanic {
						t.Fatalf("read domain: %+v", abi)
					}
				case "Change", "Empty":
					n, w := "2", 16
					if p.Function == "Empty" {
						n, w = "0", 64
					}
					for _, value := range []core.RenderValue{input, result} {
						if value.Min != n || value.Max != n || value.Element == nil || value.Element.Width != w || value.LeanType != fmt.Sprintf("Vector (BitVec %d) %s", w, n) {
							t.Fatalf("array domain: %+v", value)
						}
					}
				default:
					t.Fatal(p.Function)
				}
				_, read := core.ModelAssumptions([]*core.Program{p})["slice_read"]
				if read != (p.Function == "Read") || abi.Writable || abi.WritableReceiver {
					t.Fatalf("unexpected memory domain for %s", p.Function)
				}
			}
		})
	}
}
