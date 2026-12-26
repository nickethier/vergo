package quint

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// The tests choose Quint through PATH, so one from vergo setup must not take
// its place.
func TestMain(m *testing.M) {
	home, err := os.MkdirTemp("", "vergo-test-home-*")
	if err != nil {
		panic(err)
	}
	os.Setenv("VERGO_HOME", home)
	code := m.Run()
	os.RemoveAll(home)
	os.Exit(code)
}

func TestResolveBundled(t *testing.T) {
	path := t.TempDir()
	t.Setenv("PATH", path)
	t.Setenv("VERGO_HOME", filepath.Join(t.TempDir(), "home"))
	t.Setenv("VERGO_QUINT_BIN", "")
	t.Setenv("QUINT_HOME", "mine")
	if _, err := Resolve(); !errors.Is(err, exec.ErrNotFound) || !strings.Contains(err.Error(), "vergo setup -quint") {
		t.Fatalf("without Quint: %v", err)
	}
	if err := ExportBundled(); err != nil || os.Getenv("VERGO_QUINT_BIN") != "" {
		t.Fatal("exported a missing Quint", err)
	}
	dir, err := Bundled()
	if err != nil {
		t.Fatal(err)
	}
	own := BundledRunner(dir)
	if err := os.MkdirAll(filepath.Dir(own.Bin), 0o755); err != nil {
		t.Fatal(err)
	}
	// An incomplete copy is an error, not a reason to skip tests.
	if _, err := Resolve(); err == nil || errors.Is(err, exec.ErrNotFound) {
		t.Fatalf("incomplete copy: %v", err)
	}
	const script = "#!/bin/sh\nprintf %s \"$QUINT_HOME\"\n"
	writeFile(t, own.Bin, script, 0o755)
	check := func(bin, home string) {
		t.Helper()
		r, err := Resolve()
		if err != nil || r.Bin != bin {
			t.Fatalf("Resolve() = %+v, %v; want %s", r, err, bin)
		}
		for _, dir := range []string{"", t.TempDir()} {
			if out, err := r.run(t.Context(), dir); err != nil || out.stdout != home {
				t.Fatalf("QUINT_HOME is %q, want %q: %v", out.stdout, home, err)
			}
		}
	}
	check(own.Bin, own.Home)

	// PATH comes first, with the user's own QUINT_HOME, even if it is broken.
	other := writeFile(t, filepath.Join(path, "quint"), script, 0o755)
	check(other, "mine")
	if err := ExportBundled(); err != nil || os.Getenv("VERGO_QUINT_BIN") != "" {
		t.Fatal("replaced the quint on PATH", err)
	}
	writeFile(t, other, "#!/bin/sh\necho 0.30.0\n", 0o755)
	r, err := Resolve()
	if err != nil || r.Bin != other {
		t.Fatal(r, err)
	}
	if _, err := r.Version(t.Context()); err == nil || !strings.Contains(err.Error(), `unsupported Quint version "0.30.0"`) {
		t.Fatal(err)
	}
	t.Setenv("VERGO_QUINT_BIN", own.Bin)
	check(own.Bin, own.Home)

	// A child with an older library finds the copy through the environment.
	t.Setenv("VERGO_QUINT_BIN", "")
	if err := os.Remove(other); err != nil {
		t.Fatal(err)
	}
	if err := ExportBundled(); err != nil || os.Getenv("VERGO_QUINT_BIN") != own.Bin || os.Getenv("QUINT_HOME") != own.Home {
		t.Fatal(os.Getenv("VERGO_QUINT_BIN"), os.Getenv("QUINT_HOME"), err)
	}
	check(own.Bin, own.Home)
}
