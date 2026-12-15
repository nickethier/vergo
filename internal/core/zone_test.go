package core

import (
	"os"
	"path/filepath"
	"testing"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa/ssautil"

	"github.com/nickethier/vergo/internal/testutil"
)

func TestVerifyZonePackageStdlib(t *testing.T) {
	cfg := packageConfig(".")
	cfg.Mode = packages.LoadAllSyntax
	ps, err := packages.Load(&cfg, "net/netip")
	if err != nil {
		t.Fatal(err)
	}
	if len(ps) != 1 || len(ps[0].Errors) != 0 {
		t.Fatalf("load net/netip failed: %v", ps)
	}
	_, ssaPkgs := ssautil.AllPackages(ps, 0)
	ssaPkgs[0].Build()
	if !verifyZonePackage(ssaPkgs[0], "net/netip") {
		t.Fatal("expected stdlib net/netip zone sentinels to verify structurally")
	}
}

func TestVerifyZonePackageSynthetic(t *testing.T) {
	const modPath = "example.org/syntheticnetip"
	cases := []struct {
		name string
		src  string
		want bool
	}{
		{
			name: "valid sentinels",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
var (
	z0    unique.Handle[addrDetail]
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(addrDetail{isV6: true})
)
func Is4(h unique.Handle[addrDetail]) bool { return h == z4 }
func Is6(h unique.Handle[addrDetail]) bool { return h == z6noz }
func IsZero(h unique.Handle[addrDetail]) bool { return h == z0 }
`,
			want: true,
		},
		{
			name: "identical z4 and z6noz rejected",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
var (
	z0    unique.Handle[addrDetail]
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(addrDetail{})
)
`,
			want: false,
		},
		{
			name: "non-zero z0 rejected",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
var (
	z0    = unique.Make(addrDetail{zoneV6: "eth0"})
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(addrDetail{isV6: true})
)
`,
			want: false,
		},
		{
			name: "mutation outside init rejected",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
var (
	z0    unique.Handle[addrDetail]
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(addrDetail{isV6: true})
)
func Mutate() { z4 = z6noz }
`,
			want: false,
		},
		{
			name: "address escape rejected",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
var (
	z0    unique.Handle[addrDetail]
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(addrDetail{isV6: true})
)
func escape(p *unique.Handle[addrDetail]) bool { return p != nil }
func Use() bool { return escape(&z4) }
`,
			want: false,
		},
		{
			name: "non-constant init helper rejected",
			src: `package syntheticnetip
import "unique"
type addrDetail struct { isV6 bool; zoneV6 string }
func makeV6() addrDetail { return addrDetail{isV6: true} }
var (
	z0    unique.Handle[addrDetail]
	z4    = unique.Make(addrDetail{})
	z6noz = unique.Make(makeV6())
)
`,
			want: false,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod(modPath)), 0600); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(filepath.Join(dir, "netip.go"), []byte(tc.src), 0600); err != nil {
				t.Fatal(err)
			}
			cfg := packageConfig(dir)
			cfg.Mode = packages.LoadAllSyntax
			ps, err := packages.Load(&cfg, ".")
			if err != nil {
				t.Fatal(err)
			}
			if len(ps) != 1 || len(ps[0].Errors) != 0 {
				t.Fatalf("load failed: %v", ps)
			}
			_, ssaPkgs := ssautil.AllPackages(ps, 0)
			ssaPkgs[0].Build()
			got := verifyZonePackage(ssaPkgs[0], modPath)
			if got != tc.want {
				t.Fatalf("verifyZonePackage = %v, want %v", got, tc.want)
			}
		})
	}
}
