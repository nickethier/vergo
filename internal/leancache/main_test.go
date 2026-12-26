//go:build linux

package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// fakeLean counts its calls and compiles by copying the source.
const fakeLean = `#!/bin/sh
echo call >> "$CALLS"
case "$*" in
*Crash.lean) exit 139 ;;
*Bad.lean) echo "Bad.lean:1:0: error"; exit 1 ;;
*Slow.lean) sleep 60 ;;
"-o "*) cp "$3" "$2" ;;
esac
echo "ran $*"
`

type cacheTest struct {
	t                   *testing.T
	bin, results, calls string
	version, lean       string
}

func newCacheTest(t *testing.T) *cacheTest {
	t.Helper()
	dir := t.TempDir()
	c := &cacheTest{t: t, bin: filepath.Join(dir, "leancache"), results: filepath.Join(dir, "results"),
		calls: filepath.Join(dir, "calls"), version: "4", lean: filepath.Join(dir, "lean")}
	if out, err := exec.Command("go", "build", "-o", c.bin, ".").CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	if err := os.WriteFile(c.lean, []byte(fakeLean), 0o700); err != nil {
		t.Fatal(err)
	}
	return c
}

// run compiles in a fresh directory with these files, and returns the output,
// the exit status, the compiled module and how often Lean ran.
func (c *cacheTest) run(files map[string]string, args ...string) (out string, exit int, olean string, calls int) {
	c.t.Helper()
	dir := c.t.TempDir()
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			c.t.Fatal(err)
		}
	}
	os.Remove(c.calls)
	cmd := exec.Command(c.bin, args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH=.", "CALLS="+c.calls, "VERGO_LEANCACHE_LEAN="+c.lean,
		"VERGO_LEANCACHE_VERSION="+c.version, "VERGO_LEANCACHE_DIR="+c.results)
	data, _ := cmd.CombinedOutput()
	module, _ := os.ReadFile(filepath.Join(dir, "A.olean"))
	log, _ := os.ReadFile(c.calls)
	return string(data), cmd.ProcessState.ExitCode(), string(module), strings.Count(string(log), "call")
}

func TestReuse(t *testing.T) {
	c := newCacheTest(t)
	files := map[string]string{"A.lean": "one", "B.olean": "import"}
	args := []string{"-o", "A.olean", "A.lean"}
	out, exit, olean, calls := c.run(files, args...)
	if exit != 0 || olean != "one" || calls != 1 {
		t.Fatalf("first run: %q %d %q %d calls", out, exit, olean, calls)
	}
	again, exit, olean, calls := c.run(files, args...)
	if again != out || exit != 0 || olean != "one" || calls != 0 {
		t.Fatalf("second run: %q %d %q %d calls", again, exit, olean, calls)
	}
	// Every input matters.
	for name, change := range map[string]func() (map[string]string, []string){
		"source": func() (map[string]string, []string) {
			return map[string]string{"A.lean": "two", "B.olean": "import"}, args
		},
		"import": func() (map[string]string, []string) {
			return map[string]string{"A.lean": "one", "B.olean": "other"}, args
		},
		"no import": func() (map[string]string, []string) { return map[string]string{"A.lean": "one"}, args },
		"renamed": func() (map[string]string, []string) {
			return map[string]string{"A.lean": "one", "C.olean": "import"}, args
		},
		"argument": func() (map[string]string, []string) { return files, append([]string{"-DwarningAsError=true"}, args...) },
	} {
		changed, args := change()
		if _, calls := c.runArgs(changed, args...); calls != 1 {
			t.Errorf("changed %s: %d calls", name, calls)
		}
	}
	c.version = "5"
	if _, _, _, calls := c.run(files, args...); calls != 1 {
		t.Errorf("changed version: %d calls", calls)
	}
}

func (c *cacheTest) runArgs(files map[string]string, args ...string) (int, int) {
	c.t.Helper()
	_, exit, _, calls := c.run(files, args...)
	return exit, calls
}

func TestFailures(t *testing.T) {
	c := newCacheTest(t)
	for _, tc := range []struct {
		file        string
		exit, again int
	}{{"Bad.lean", 1, 0}, {"Crash.lean", 139, 1}} {
		files := map[string]string{tc.file: ""}
		if exit, calls := c.runArgs(files, tc.file); exit != tc.exit || calls != 1 {
			t.Errorf("%s: exit %d after %d calls", tc.file, exit, calls)
		}
		if exit, calls := c.runArgs(files, tc.file); exit != tc.exit || calls != tc.again {
			t.Errorf("%s again: exit %d after %d calls", tc.file, exit, calls)
		}
	}
}

// Lean can read anything while it runs a program.
func TestProgramsRunAgain(t *testing.T) {
	c := newCacheTest(t)
	for _, args := range [][]string{{"--version"}, {"--run", "A.lean"}, {"/tmp/A.lean"}, {"A.lean", "B.lean"}} {
		for range 2 {
			if exit, calls := c.runArgs(map[string]string{"A.lean": ""}, args...); exit != 0 || calls != 1 {
				t.Errorf("%q: exit %d after %d calls", args, exit, calls)
			}
		}
	}
}

func TestDamagedAndEarlierResults(t *testing.T) {
	c := newCacheTest(t)
	files := map[string]string{"A.lean": "one"}
	c.run(files, "A.lean")
	saved := filepath.Join(c.results, "new")
	entries, err := os.ReadDir(saved)
	if err != nil || len(entries) != 1 {
		t.Fatal(entries, err)
	}
	name := entries[0].Name()
	// A result of an earlier run of the pull request is kept for the next one.
	if err := os.Rename(saved, filepath.Join(c.results, "earlier")); err != nil {
		t.Fatal(err)
	}
	if _, calls := c.runArgs(files, "A.lean"); calls != 0 {
		t.Errorf("did not use the earlier result")
	}
	if _, err := os.Stat(filepath.Join(saved, name)); err != nil {
		t.Error(err)
	}
	for _, dir := range []string{"new", "earlier"} {
		file := filepath.Join(c.results, dir, name)
		data, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		data[len(data)-1]++
		if err := os.WriteFile(file, data, 0o600); err != nil {
			t.Fatal(err)
		}
	}
	if _, calls := c.runArgs(files, "A.lean"); calls != 1 {
		t.Errorf("used a damaged result")
	}
}
