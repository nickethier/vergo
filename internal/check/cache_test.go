package check

import (
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"time"
)

func TestCache(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "sub", "A-1.olean")
	if _, err := readCached(file); err == nil {
		t.Error("read a missing file")
	}
	if err := writeCached(file, []byte("module")); err != nil {
		t.Fatal(err)
	}
	if got, err := readCached(file); err != nil || string(got) != "module" {
		t.Errorf("%q %v", got, err)
	}
	data, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	for _, damaged := range [][]byte{nil, data[:10], data[:len(data)-1], append(data[:len(data)-1:len(data)-1], 'E')} {
		if err := os.WriteFile(file, damaged, 0600); err != nil {
			t.Fatal(err)
		}
		if got, err := readCached(file); err == nil {
			t.Errorf("read %q from a damaged file", got)
		}
	}
	dir = filepath.Dir(file)
	old := time.Now().Add(-2 * cacheAge)
	for _, name := range []string{"B-1.olean", "new-1.tmp", "other.txt"} {
		path := filepath.Join(dir, name)
		if err := os.WriteFile(path, nil, 0600); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(path, old, old); err != nil {
			t.Fatal(err)
		}
	}
	pruneCache(dir, time.Now().Add(-cacheAge))
	entries, err := os.ReadDir(dir)
	if err != nil || len(entries) != 2 || entries[0].Name() != "A-1.olean" || entries[1].Name() != "other.txt" {
		t.Errorf("%v %v", entries, err)
	}
}

func TestCompileCached(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean 4.22.0 required")
	}
	cache := t.TempDir()
	t.Setenv("XDG_CACHE_HOME", cache)
	if runtime.GOOS == "darwin" {
		t.Setenv("HOME", cache)
	}
	count := func() int {
		dir, err := os.UserCacheDir()
		if err != nil {
			t.Fatal(err)
		}
		files, err := filepath.Glob(filepath.Join(dir, "vergo", "lean", "*"))
		if err != nil {
			t.Fatal(err)
		}
		return len(files)
	}
	compile := func(want int, fact string) {
		t.Helper()
		base, err := compileOrKeep(t, Module{"Base", "theorem base : " + fact + " := by decide\n"})
		if err != nil {
			t.Fatal(err)
		}
		top, err := compileOrKeep(t, Module{"Top", "import Base\ndef top := base\n"}, base)
		if err != nil || len(top.files) != 2 {
			t.Fatal(len(top.files), err)
		}
		if n := count(); n != want {
			t.Errorf("%d files, want %d", n, want)
		}
		p, err := newProject()
		if err != nil {
			t.Fatal(err)
		}
		defer p.close()
		if err := p.add(top); err != nil {
			t.Fatal(err)
		}
		if out, err := p.build("Use", Module{"Use", "import Top\nexample : " + fact + " := top\n"}, false); err != nil {
			t.Errorf("%v %s", err, out)
		}
	}
	compile(2, "1 + 1 = 2")
	compile(2, "1 + 1 = 2")
	// The second library has the same source but another import.
	compile(4, "1 + 2 = 3")
}

func compileOrKeep(t *testing.T, m Module, imports ...Compiled) (Compiled, error) {
	t.Helper()
	if c, kept, err := Cached(m, imports...); err != nil || kept {
		return c, err
	}
	c, err := CompileCached(t.Context(), m, imports...)
	if again, kept, e := Cached(m, imports...); err == nil && (e != nil || !kept || len(again.files) != len(c.files)) {
		t.Errorf("%s was not kept: %v", m.Name, e)
	}
	return c, err
}

func TestCacheLeanVersion(t *testing.T) {
	m := Module{"Base", "def base := 42"}
	if cacheName(m, nil, "Lean A") == cacheName(m, nil, "Lean B") {
		t.Fatal("cache entry reused across Lean builds")
	}
}
