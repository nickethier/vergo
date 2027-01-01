package modstate

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/structured"
	"github.com/nickethier/vergo/internal/testutil"
)

const localPath = "github.com/nickethier/vergo/internal/modstate/testdata/local"

func TestLocalRange(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		src, err := mc.Load(t.Context(), ".", mc.Selection{Patterns: []string{"./testdata/local"}, GOOS: "linux", GOARCH: arch})
		if err != nil {
			t.Fatal(err)
		}
		target := mc.Target{Package: localPath, Name: "Scan"}
		check, err := Local(src, target)
		if err != nil {
			t.Fatal(err)
		}
		if len(check.Required) != 10 || check.Source == ([32]byte{}) || check.Target != target {
			t.Fatalf("bad local model: %+v", check)
		}
		if err := ValidateLocal(src, target, check); err != nil {
			t.Fatal(err)
		}
		want := map[string]string{"header": ":6:2", "initiation": ":9:4", "assert": ":10:4", "exit": ":16:2", "continue.header": ":13:4", "continue.progress": ":13:4", "continue.preservation": ":9:4", "fallthrough.header": ":16:2", "fallthrough.progress": ":16:2", "fallthrough.preservation": ":9:4"}
		maxInt := uint64(1)<<(src.Width-1) - 1
		for _, entry := range check.Required {
			phase, at, _ := strings.Cut(entry.Origin.Site, " ")
			suffix, found := want[phase]
			if !found || !strings.HasSuffix(at, "local.go"+suffix) || entry.Origin.Program != localPath+".Scan" || entry.Claim.Spec().Width != src.Width {
				t.Fatalf("incorrect site %+v", entry.Origin)
			}
			delete(want, phase)
			for _, n := range []uint64{0, 1, 2, 3, maxInt} {
				for _, i := range []uint64{0, 1, 2, maxInt - 1, maxInt} {
					for _, v := range []uint64{0, 1, ^uint64(0)} {
						if ok, err := entry.Claim.Eval([]uint64{n, i, v}); err != nil || !ok {
							t.Fatalf("%s length=%d i=%d v=%d: %v,%v", phase, n, i, v, ok, err)
						}
					}
				}
			}
		}
		if len(want) != 0 {
			t.Fatalf("missing sites %v", want)
		}
		for _, mutate := range []func(*StateCheck){
			func(c *StateCheck) { c.Required = c.Required[1:] },
			func(c *StateCheck) { c.Required[1].Origin.Site = "elsewhere" },
			func(c *StateCheck) { c.Required[1].Claim = c.Required[0].Claim },
			func(c *StateCheck) { c.Source[0] ^= 1 },
		} {
			changed := check
			changed.Required = slices.Clone(check.Required)
			mutate(&changed)
			if err := ValidateLocal(src, target, changed); err == nil {
				t.Fatal("accepted tampered model")
			}
		}
	}
}

func TestLocalCallEachIteration(t *testing.T) {
	src, err := mc.Load(t.Context(), ".", mc.Selection{Patterns: []string{"./testdata/local"}})
	if err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"ScanCalls", "MissingGuard"} {
		check, err := Local(src, mc.Target{Package: localPath, Name: name})
		if err != nil {
			t.Fatal(err)
		}
		var call *logic.Obligation
		for _, r := range check.Required {
			if strings.HasPrefix(r.Origin.Site, "call.Positive.requires.1[") {
				if call != nil || !strings.Contains(r.Origin.Site, "local_test.go:7:2") {
					t.Fatal(r.Origin)
				}
				call = r.Claim
			}
		}
		if call == nil {
			t.Fatalf("no per-iteration check for %s", name)
		}
		for n := range uint64(5) {
			for i := range uint64(5) {
				for v := range uint64(3) {
					want := name == "ScanCalls" || i >= n || v != 0
					if ok, err := call.Eval([]uint64{n, i, v}); err != nil || ok != want {
						t.Fatalf("%s length=%d i=%d v=%d: %v,%v", name, n, i, v, ok, err)
					}
				}
			}
		}
	}
}

func TestLocalRejectsUnsupported(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	mod := strings.TrimSpace(testutil.GoMod("example.org/scans")) + ".0\n\nrequire github.com/nickethier/vergo/pkg v0.0.0\nreplace github.com/nickethier/vergo/pkg => " + fmt.Sprintf("%q", filepath.ToSlash(filepath.Join(root, "pkg"))) + "\n"
	const loop = `for i,v:=range xs {
	if contract.Spec {var c contract.C; c.Invariant(0<=i); c.Assert(i<len(xs))}
	if v==0 {continue}
	_=v
}`
	cases := map[string][2]string{
		"Mutate":      {"_=v", "xs[i]=v"},
		"Slice":       {"_=v", "xs=xs[:i]"},
		"Counter":     {"_=v", "i++"},
		"Element":     {"_=v", "v++"},
		"Extra":       {"_=v", "_=v; panic(i)"},
		"HiddenAlias": {"_=v", "_=hidden(v)"},
		"Call":        {"_=v", "_=change(v)"},
		"NoContract":  {"_=v", "_=plain(v)"},
		"Argument":    {"_=v", "_=plain(v+1)"},
		"Late":        {"if contract.Spec", "_=v; if contract.Spec"},
		"Fake":        {"contract.Spec", "fake"},
		"AliasType":   {"var c contract.C", "var c Alias"},
		"Initializer": {"if contract.Spec", "if i++;contract.Spec"},
		"WrongSlice":  {"len(xs)", "len(xs[:])"},
		"HiddenCall":  {"len(xs)", "size(xs)"},
		"WrongTerm":   {"0<=i", "0<=v"},
		"Defer":       {"c.Assert", "defer c.Assert"},
		"Escape":      {"c.Assert", "_= &c; c.Assert"},
		"Break":       {"continue", "break"},
		"Label":       {"continue", "continue outer"},
	}
	code := `package scans
import "github.com/nickethier/vergo/pkg/contract"
type Alias = contract.C
const fake=false
func change(x uint64)uint64{return x+1}
func size(xs []uint64)int{return len(xs)}
func plain(x uint64)uint64{return x}
var hidden=plain
`
	for name, bad := range cases {
		body := strings.Replace(loop, bad[0], bad[1], 1)
		if name == "Label" {
			body = "outer: " + body
		}
		code += "func " + name + "(xs []uint64){" + body + "}\n"
	}
	for file, body := range map[string]string{"go.mod": mod, "scan.go": code} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	src, err := mc.Load(t.Context(), dir, mc.Selection{Patterns: []string{"."}})
	if err != nil {
		t.Fatal(err)
	}
	for name := range cases {
		if _, err := Local(src, mc.Target{Package: "example.org/scans", Name: name}); !errors.Is(err, structured.ErrUnsupported) {
			t.Errorf("%s: %v", name, err)
		}
	}
}
