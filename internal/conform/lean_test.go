package conform

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

func leanFixture(t *testing.T, dir, fn string) (Plan, *core.Program) {
	t.Helper()
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	p, err := core.Load(dir, ".", fn)
	if err != nil {
		t.Fatal(err)
	}
	plan, err := NewPlan(manifest.Target{Name: "example", Func: fn, Package: "."}, "linux/amd64", p)
	if err != nil {
		t.Fatal(err)
	}
	return plan, p
}

func TestLeanTake(t *testing.T) {
	plan, p := leanFixture(t, "../../testdata/module", "Quota.Take")
	cases := []Case{
		{Version, "take", []string{"100", "30"}},
		{Version, "reject\nrequest", []string{"100", "18446744073709551615"}},
		{Version, "equality", []string{"100", "100"}},
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, _, err := RunLean(ctx, plan, p, cases, 0); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled batch returned %v", err)
	}
	if _, _, err := RunLean(t.Context(), plan, p, cases[:0], 0); err == nil {
		t.Fatal("empty batch")
	}
	if _, _, err := RunLean(t.Context(), plan, p, []Case{cases[0], cases[0]}, 0); err == nil {
		t.Fatal("duplicate case")
	}
	out, digest, err := RunLean(t.Context(), plan, p, cases, 0)
	if err != nil {
		t.Fatal(err)
	}
	model, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if digest != fmt.Sprintf("%x", sha256.Sum256([]byte(model))) {
		t.Fatalf("wrong digest %s", digest)
	}
	for i, want := range [][]string{{"70", "true"}, {"100", "false"}, {"0", "true"}} {
		if out[i].ID != cases[i].ID || out[i].Status != core.Returned || !slices.Equal(out[i].Results, want) {
			t.Fatal(out)
		}
	}
	// Leave the IR and interpreter alone. The observed result must follow
	// a changed executable definition even when its signature is unchanged.
	driver, err := leanDriver(abi, 0)
	if err != nil {
		t.Fatal(err)
	}
	// Discard the agreement certificate, which correctly fails after mutation.
	prefix, _, ok := strings.Cut(model, abi.Declaration)
	if !ok {
		t.Fatalf("missing %s", abi.Declaration)
	}
	mutated := prefix + abi.Declaration + " := (" + abi.Binders[0].Name + ", false)\n"
	out, err = executeLean(t.Context(), plan, mutated, driver, cases[:1])
	if err != nil {
		t.Fatal(err)
	}
	if !slices.Equal(out[0].Results, []string{"100", "false"}) {
		t.Fatal(out)
	}
}

func TestLeanArithmetic(t *testing.T) {
	dir := t.TempDir()
	for file, src := range map[string]string{
		"go.mod": "module example.org/math\n\ngo 1.26\n",
		"math.go": `package math

func Divide(a, b int) (int, int) { return a/b, a%b }
type Counter struct{ Count int }
func (c *Counter) Add(n int) int { c.Count += n; return c.Count }
func Loop(n int) int { for n>0 { n-- }; return n }
func Flag(b bool, x uint64) (bool, uint64, bool) { return !b, x, b }
`} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	t.Run("tuple", func(t *testing.T) {
		plan, p := leanFixture(t, dir, "Flag")
		cases := []Case{{Version, "flag", []string{"false", "18446744073709551615"}}}
		out, _, err := RunLean(t.Context(), plan, p, cases, 0)
		if err != nil {
			t.Fatal(err)
		}
		if !slices.Equal(out[0].Results, []string{"true", "18446744073709551615", "false"}) {
			t.Fatal(out)
		}
	})
	t.Run("signed", func(t *testing.T) {
		plan, p := leanFixture(t, dir, "Divide")
		cases := []Case{{Version, "negative", []string{"-7", "2"}}, {Version, "panic", []string{"1", "0"}}, {Version, "positive", []string{"8", "3"}}}
		out, _, err := RunLean(t.Context(), plan, p, cases, 0)
		if err != nil {
			t.Fatal(err)
		}
		if !slices.Equal(out[0].Results, []string{"-3", "-1"}) || out[1].Status != core.Panicked || !slices.Equal(out[2].Results, []string{"2", "2"}) {
			t.Fatal(out)
		}
	})
	t.Run("write", func(t *testing.T) {
		plan, p := leanFixture(t, dir, "Counter.Add")
		cases := []Case{{Version, "a", []string{"7", "-2"}}, {Version, "b", []string{"7", "2"}}}
		out, _, err := RunLean(t.Context(), plan, p, cases, 0)
		if err != nil {
			t.Fatal(err)
		}
		for i, v := range []string{"5", "9"} {
			if !slices.Equal(out[i].Results, []string{v}) || !slices.Equal(out[i].PostState, []string{v}) {
				t.Fatal(out)
			}
		}
	})
	t.Run("fuel", func(t *testing.T) {
		plan, p := leanFixture(t, dir, "Loop")
		cases := []Case{{Version, "short", []string{"0"}}, {Version, "long", []string{"100"}}}
		out, _, err := RunLean(t.Context(), plan, p, cases, 2)
		if err != nil {
			t.Fatal(err)
		}
		if out[0].Status != core.Returned || out[1].Status != core.Exhausted {
			t.Fatal(out)
		}
	})
}

func TestLeanProtocol(t *testing.T) {
	plan := Plan{Results: []Field{{Type: "bool", Bits: 1}}}
	cases := []Case{{Version, "a", nil}}
	for _, bad := range []string{"", `["a","returned"]`, `["b","panic"]`, `["a","timeout"]`, `["a","returned","1"]`, `["a","panic","true"]`, `["a","panic"]["a","panic"]`, `["a","panic"]garbage`} {
		if _, err := decodeLean(plan, cases, []byte(bad)); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	out, err := decodeLean(plan, cases, []byte(`["a","rejected"]`))
	if err != nil || out[0].Status != core.Rejected {
		t.Fatalf("unexpected rejection %v %v", out, err)
	}
	if _, err := leanDriver(core.RenderInterface{Adapter: "checked-option"}, 0); err == nil {
		t.Fatal("accepted ambiguous Option")
	}
}
