package conform

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestDomainEnumeration(t *testing.T) {
	const dir = "../../testdata/module"
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	root, err := core.Load(dir, ".", "Quota.Take")
	if err != nil {
		t.Fatal(err)
	}
	p, err := NewPlan(manifest.Target{Name: "take", Package: ".", Func: "Quota.Take"}, "linux/amd64", root)
	if err != nil {
		t.Fatal(err)
	}
	d := Domain{Bounds: map[string]Bounds{"input[0].Remaining": {"9", "10"}, "input[1]": {"8", "11"}}, Guards: []Guard{{"input[1]", "==", "99"}}}
	batch, r, err := GenerateDomain(t.Context(), p, root, d, 3)
	if err != nil || !r.Truncated || r.Size != "8" || !r.Subset || len(r.Guards) != 2 || len(batch.Cases) != 3 {
		t.Fatal(batch, r, err)
	}
	for i, x := range []string{"9", "8", "10"} {
		if !slices.Equal(batch.Cases[i].Inputs, []string{"9", x}) {
			t.Fatal(batch)
		}
	}
	if r.Guards[0].True != 0 || r.Guards[0].False != 3 || r.Guards[1].Source != "ir.entry" || r.Guards[1].True != 1 || r.Guards[1].False != 2 {
		t.Fatal(r)
	}
	batch, r, err = GenerateDomain(t.Context(), p, root, d, 20)
	if err != nil || r.Truncated || batch.Attempts != 8 || len(batch.Cases) != 8 {
		t.Fatal(batch, r, err)
	}
	seen := map[string]bool{}
	for _, c := range batch.Cases {
		seen[strings.Join(c.Inputs, ",")] = true
	}
	if len(seen) != 8 {
		t.Fatal(batch)
	}
	d.Guards[0].Right = "18446744073709551616"
	if _, _, err := GenerateDomain(t.Context(), p, root, d, 2); err == nil {
		t.Fatal("accepted overflowing guard")
	}
	d.Guards = nil
	d.Bounds["input[1]"] = Bounds{"11", "8"}
	if _, _, err := GenerateDomain(t.Context(), p, root, d, 2); err == nil {
		t.Fatal("accepted reversed bounds")
	}
}

func TestDomainLargeRanges(t *testing.T) {
	p := Plan{Inputs: []Field{{"i", "int64", 64, true}, {"b", "bool", 1, false}}}
	d := Domain{Bounds: map[string]Bounds{"i": {"-9223372036854775808", "9223372036854775807"}, "b": {"false", "true"}}}
	axes, size, err := d.axes(p)
	if err != nil || size.String() != "36893488147419103232" {
		t.Fatal(size, err)
	}
	cs := enumerate(axes, nil, 3)
	if !slices.Equal(cs[1].Inputs, []string{"-9223372036854775808", "true"}) || !slices.Equal(cs[2].Inputs, []string{"-9223372036854775807", "false"}) {
		t.Fatal(cs)
	}
}

func TestDomainEqualityMutation(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod("example.org/limit")), 0600); err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(dir, "limit.go")
	src := "package limit\nfunc Allow(n uint64) bool {if n > 1337{return false};return true}"
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	p, root := leanFixture(t, dir, "Allow")
	d := Domain{Bounds: map[string]Bounds{"input[0]": {"0", "18446744073709551615"}}}
	b, r, err := GenerateDomain(t.Context(), p, root, d, 3)
	if err != nil || !r.Truncated || len(r.Guards) != 1 || r.Guards[0].True != 1 || r.Guards[0].False != 2 {
		t.Fatal(b, r, err)
	}
	l, _, err := RunLean(t.Context(), p, root, b.Cases, 0)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(strings.Replace(src, ">", ">=", 1)), 0600); err != nil {
		t.Fatal(err)
	}
	g, err := RunNative(t.Context(), dir, p, root, b.Cases)
	if err != nil {
		t.Fatal(err)
	}
	c, err := p.Compare(b.Cases, l, g)
	if err != nil || c.Compared != 3 || c.Mismatched != 1 || c.First.Case.Inputs[0] != "1337" {
		t.Fatal(c, err)
	}
}
