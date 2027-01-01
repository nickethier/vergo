package modreplay

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/testutil"
)

func replaySites(t *testing.T, dir string, sel mc.Selection, target mc.Target) map[string][]mc.Site {
	t.Helper()
	src, err := mc.Load(t.Context(), dir, sel)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := mc.Prepare(src); err != nil {
		t.Fatal(err)
	}
	inv, err := mc.DiscoverCalls(src, []mc.Target{target})
	if err != nil {
		t.Fatal(err)
	}
	sites := map[string][]mc.Site{}
	for _, site := range inv.Sites {
		sites[site.Caller.Name] = append(sites[site.Caller.Name], site)
	}
	return sites
}

func TestReplayQuota(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"../modcontract/testdata/client", "../modcontract/testdata/mutants"}}
	target := mc.Target{Package: "github.com/nickethier/vergo/internal/modcontract/testdata/quota", Name: "Remaining"}
	sites := replaySites(t, ".", sel, target)
	for _, name := range []string{"Available", "Reversed", "Discard", "Swapped"} {
		if len(sites[name]) != 1 {
			t.Fatalf("missing site for %s", name)
		}
		inputs := []uint64{0, 1}
		if name == "Swapped" {
			inputs = []uint64{1, 0}
		}
		got, err := Observe(t.Context(), ".", sel, sites[name][0], inputs)
		if err != nil || !slices.Equal(got, []uint64{0, 1}) {
			t.Fatalf("%s: got %v,%v", name, got, err)
		}
	}
}

func TestReplayReachability(t *testing.T) {
	dir := t.TempDir()
	const code = `package trace
func F(b bool,n uint8)uint8{return n}
func After(b bool,n uint8){ F(b,n+1); panic(n) }
func Before(b bool,n uint8)uint8{return F(b,1/n)}
func Twice(n uint8)uint8{return F(false,n)+F(true,n+1)}
func Repeat(n uint8){ F(false,n); if n>0 {Repeat(n-1)} }
`
	for file, data := range map[string]string{
		"go.mod":        testutil.GoMod("example.org/trace"),
		"trace.go":      code,
		"trace_test.go": "package trace\nfunc init(){panic(1)}",
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	sel := mc.Selection{Patterns: []string{"."}}
	sites := replaySites(t, dir, sel, mc.Target{Package: "example.org/trace", Name: "F"})
	for _, tc := range []struct {
		name         string
		index        int
		inputs, want []uint64
	}{
		{"After", 0, []uint64{1, 255}, []uint64{1, 0}},
		{"Before", 0, []uint64{0, 0}, nil},
		{"Twice", 0, []uint64{10}, []uint64{0, 10}},
		{"Twice", 1, []uint64{10}, []uint64{1, 11}},
		{"Repeat", 0, []uint64{1}, nil},
		{"After", 0, []uint64{2, 0}, nil},
		{"After", 0, []uint64{0, 256}, nil},
	} {
		if len(sites[tc.name]) <= tc.index {
			t.Fatalf("missing site %s", tc.name)
		}
		got, err := Observe(t.Context(), dir, sel, sites[tc.name][tc.index], tc.inputs)
		if (err == nil) != (tc.want != nil) || !slices.Equal(got, tc.want) {
			t.Errorf("%+v: %v %v", tc, got, err)
		}
	}
	stale := sites["Twice"][0]
	stale.Ordinal++
	if _, err := Observe(t.Context(), dir, sel, stale, []uint64{1}); err == nil {
		t.Fatal("accepted stale occurrence")
	}
	if got, err := os.ReadFile(filepath.Join(dir, "trace.go")); err != nil || string(got) != code {
		t.Fatal("modified production source")
	}
}
