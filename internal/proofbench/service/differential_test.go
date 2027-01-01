package service

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/proofbench"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestCorpus(t *testing.T) {
	want := map[string]bool{}
	for _, c := range proofbench.Cases() {
		if c.Group == "service" {
			if c.Dir != "testdata/rules/shop" || c.Expected != "proved" {
				t.Fatal(c)
			}
			want[c.Name] = true
		}
	}
	for _, f := range features {
		if !want[f.rule] {
			t.Fatal(f)
		}
		delete(want, f.rule)
	}
	if len(want) > 0 {
		t.Fatalf("unmodeled service rules: %v", want)
	}
}

func readFile(t *testing.T, path string) []byte {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// Compile exactly the snapshots that passed review. The test binary runs
// once per feature so its startup and Go observations can be timed separately.
func TestDifferential(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil && os.Getenv("VERGO_L8") != "1" {
		t.Skip("requires Lean 4.22.0")
	}
	if runtime.GOOS != "linux" || runtime.GOARCH != "amd64" {
		t.Skip("reviewed for linux/amd64 only")
	}
	const shop = "../../../testdata/rules/shop/"
	impl, rules := readFile(t, shop+"shop.go"), readFile(t, shop+"shop_test.go")
	if err := review(impl, rules); err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	for name, data := range map[string][]byte{
		"shop.go":        impl,
		"shop_test.go":   rules,
		"probes_test.go": readFile(t, "testdata/probes_test.go"),
		"go.mod":         []byte(testutil.GoMod("example.com/shop")),
	} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	bin := filepath.Join(dir, "probe.test")
	start := time.Now()
	cmd := exec.CommandContext(t.Context(), "go", "test", "-c", "-o", bin, ".")
	cmd.Dir = dir
	cmd.Env = append(gotarget.Platform("linux/amd64").Environ(), "GOWORK=off", "GOFLAGS=")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	t.Logf("shared Go build %v", time.Since(start))
	view := readFile(t, "testdata/View.lean")
	start = time.Now()
	if _, out, err := check.Run(string(view) + string(readFile(t, "testdata/ViewAudit.lean"))); err != nil {
		t.Fatalf("slice projection: %v\n%s", err, out)
	}
	t.Logf("shared slice audit %v", time.Since(start))
	for _, f := range features {
		t.Run(f.rule, func(t *testing.T) {
			run := exec.CommandContext(t.Context(), bin, "-test.run=^TestProbes$")
			run.Dir = t.TempDir()
			run.Env = append(os.Environ(), "PROBE="+f.module)
			start := time.Now()
			if out, err := run.CombinedOutput(); err != nil {
				t.Fatalf("%v\n%s", err, out)
			}
			elapsed := time.Since(start)
			examples := readFile(t, filepath.Join(run.Dir, "examples.lean"))
			if f.module == "State" || f.module == "Withdraw" {
				checkStorage(t, dir, f, examples)
			}
			n := bytes.Count(examples, []byte("example : "))
			if n != f.observations {
				t.Fatalf("%d observations, want %d", n, f.observations)
			}
			src := readFile(t, f.module+".lean")
			audit := []byte("#print axioms checked")
			if bytes.Count(src, audit) != 1 {
				t.Fatal("missing or repeated audit")
			}
			if f.module == "Sum" || f.module == "Contains" {
				checkInduction(t, dir, f, src, examples)
				examples = bytes.Join([][]byte{view, examples}, nil)
			}
			program := bytes.Replace(src, audit, append(examples, audit...), 1)
			start = time.Now()
			_, output, err := check.Run(string(program))
			if err != nil {
				t.Fatalf("%v\n%s", err, output)
			}
			t.Logf("%d observations, Go %v, Lean %v, %s", n, elapsed, time.Since(start), output)
		})
	}
}
