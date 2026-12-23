package conform

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/testutil"
)

func nativeFixture(t *testing.T, dir, name string) (Plan, *core.Program) {
	t.Helper()
	p, err := core.Load(dir, ".", name)
	if err != nil {
		t.Fatal(err)
	}
	plan, err := NewPlan(manifest.Target{Name: "native", Package: ".", Func: name}, os.Getenv("GOOS")+"/"+os.Getenv("GOARCH"), p)
	if err != nil {
		t.Fatal(err)
	}
	return plan, p
}

func TestNativeBinaries(t *testing.T) {
	if runtime.GOOS != "linux" || runtime.GOARCH != "amd64" {
		t.Skip("linux cross-execution matrix")
	}
	t.Setenv("GOOS", "linux")
	dir := t.TempDir()
	put := func(name, body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	put("go.mod", testutil.GoMod("example.org/native"))
	put("skip_test.go", "package native\nfunc init(){ panic(42) }")
	put("native.go", `package native
 func Add(i int) int{return i+1}
 type Counter struct { N uint64 }
 func (c *Counter) Add(n uint64) bool {c.N+=n;return c.N>0}
 type Level int8
 func (l Level) Up(n int8) Level {return l+Level(n)}
 `)
	for _, x := range []struct{ arch, max, min string }{{"amd64", "9223372036854775807", "-9223372036854775808"}, {"386", "2147483647", "-2147483648"}} {
		t.Setenv("GOARCH", x.arch)
		plan, p := nativeFixture(t, dir, "Add")
		got, err := RunNative(t.Context(), dir, plan, p, []Case{{Version, "wrap", []string{x.max}}})
		if err != nil || !slices.Equal(got[0].Results, []string{x.min}) {
			t.Fatalf("Add/%s: %+v, %v", x.arch, got, err)
		}
		plan, p = nativeFixture(t, dir, "Level.Up")
		got, err = RunNative(t.Context(), dir, plan, p, []Case{{Version, "named", []string{"127", "1"}}})
		if err != nil || !slices.Equal(got[0].Results, []string{"-128"}) {
			t.Fatalf("Level.Up/%s: %+v, %v", x.arch, got, err)
		}
		const quota = "../../testdata/module"
		plan, p = nativeFixture(t, quota, "Quota.Take")
		got, err = RunNative(t.Context(), quota, plan, p, []Case{{Version, "equal", []string{"30", "30"}}, {Version, "reject", []string{"30", "18446744073709551615"}}})
		if err != nil || !slices.Equal(got[0].Results, []string{"0", "true"}) || !slices.Equal(got[1].Results, []string{"30", "false"}) {
			t.Fatalf("Take/%s: %+v, %v", x.arch, got, err)
		}
	}
	t.Setenv("GOARCH", "amd64")
	plan, p := nativeFixture(t, dir, "Counter.Add")
	// Change only native code after extraction. The runner must execute the
	// changed symbol, including its side effects, not the loaded program.
	put("native.go", `package native
 import "fmt"
 type Counter struct{N uint64}
 func(c *Counter)Add(n uint64)bool{fmt.Println("noise");if n==0{panic(uint64(42))};c.N+=n+1;return false}`)
	cases := []Case{{Version, "a", []string{"2", "3"}}, {Version, "b", []string{"2", "3"}}, {Version, "p", []string{"1", "0"}}}
	got, err := RunNative(t.Context(), dir, plan, p, cases)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range got[:2] {
		if !slices.Equal(r.PostState, []string{"6"}) || !slices.Equal(r.Results, []string{"false"}) {
			t.Fatal(r)
		}
	}
	if got[2].Status != core.Panicked || got[2].Fault != "42" || !slices.Equal(got[2].PostState, []string{"1"}) {
		t.Fatal(got)
	}
	// An abrupt exit cannot yield a partial success or retain adapter files.
	put("native.go", `package native
 import "os"
 type Counter struct{N uint64}
 func(c *Counter)Add(n uint64)bool{os.Exit(3);return true}`)
	tmp := t.TempDir()
	t.Setenv("TMPDIR", tmp)
	if _, err = RunNative(t.Context(), dir, plan, p, cases); err == nil {
		t.Fatal("accepted crashed adapter")
	}
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err = RunNative(ctx, dir, plan, p, cases); !errors.Is(err, context.Canceled) {
		t.Fatal(err)
	}
	if files, err := filepath.Glob(filepath.Join(tmp, "vergo-native-*")); err != nil || len(files) > 0 {
		t.Fatalf("leftover adapters %v: %v", files, err)
	}
}

func TestNativeRunner(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("PATH", dir)
	if _, err := nativeRunner("plan9", "arm"); !errors.Is(err, exec.ErrNotFound) {
		t.Fatal(err)
	}
	if runtime.GOOS == "windows" {
		return
	}
	path := filepath.Join(dir, "go_plan9_arm_exec")
	if err := os.WriteFile(path, []byte("#!/bin/sh\nexit 1\n"), 0700); err != nil {
		t.Fatal(err)
	}
	if got, err := nativeRunner("plan9", "arm"); got != path || err != nil {
		t.Fatalf("%q %v", got, err)
	}
}
