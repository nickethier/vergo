package incremental

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/testutil"
)

// Each measurement is an entire VerifySnapshot call. Include both graph
// collections and fresh evidence validation. Allocation counts cover this
// Go process, not its go list and package loading subprocesses.
func TestSessionEdits(t *testing.T) {
	dir := t.TempDir()
	write := func(file, content string) {
		t.Helper()
		path := filepath.Join(dir, file)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/session"))
	const helper = "package dep\nfunc Add(x,y uint8) uint8 {return x+y}\n"
	write("dep/dep.go", helper)
	write("other/other.go", "package other\nconst Unrelated = 1\n")
	const src = `package example
import "example.org/session/dep"
func RuleCaller(x,y uint8) bool{return dep.Add(x,y)-y==x}
func RuleLocal(x bool) bool{return !!x==x}
`
	write("example_test.go", src)
	s := Selection{Dir: dir, Patterns: []string{"."}}
	active := Options{Policy: engine.RequireNative, Budget: 2 * time.Minute, CacheDir: t.TempDir(), Session: new(Session)}
	measured := os.Getenv("VERGO_N8") == "1"
	run := func(label string, opts Options, want Decision, hit bool, reused int) Report {
		t.Helper()
		var start, end runtime.MemStats
		if measured {
			runtime.ReadMemStats(&start)
		}
		begin := time.Now()
		r, m, err := VerifySnapshot(t.Context(), s, opts)
		elapsed := time.Since(begin)
		if measured {
			runtime.ReadMemStats(&end)
		}
		if err != nil || r.Decision != want || r.AnalysisReused != hit || len(r.Roots) != 2 || len(r.Claims) != 2 || !m.Matches(m.Digest) {
			t.Fatalf("%s: %v %+v", label, err, r)
		}
		n := 0
		for i := range r.Claims {
			e := &r.Claims[i].Evidence[0]
			if e.Reused {
				n++
			}
			if e.Status == engine.Candidate && e.Native == nil {
				t.Fatal("missing recheck")
			}
			e.RequestID = ""
			e.Reused = false
		}
		if n != reused {
			t.Fatalf("%s: %d hits want %d", label, n, reused)
		}
		if measured {
			t.Logf("%s wall=%v allocated=%d analysis_hit=%t candidate_hits=%d", label, elapsed, end.TotalAlloc-start.TotalAlloc, hit, n)
		}
		r.AnalysisReused = false
		return r
	}
	compare := func(label string, want Decision, hit bool, reused int) Report {
		t.Helper()
		r := run(label, active, want, hit, reused)
		if measured || label == "import" {
			clean := run(label+" clean", Options{Policy: active.Policy, Budget: active.Budget}, want, false, 0)
			if !reflect.DeepEqual(clean, r) {
				t.Fatalf("%s: clean and incremental results differ", label)
			}
		}
		return r
	}
	cold := compare("cold", Checked, false, 0)
	// Reports are caller-owned. Mutating a returned header cannot modify
	// the selected plan in the next run.
	*cold.Roots[0].Claim = logic.Obligation{}
	cold.Manifest[0].Program = ""
	cold.Claims[0].Origins[0].Program = ""
	warm := compare("warm", Checked, true, 2)
	if warm.Manifest[0].Program == "" || warm.Claims[0].Origins[0].Program == "" || len(warm.Roots[0].Claim.Bytes()) == 0 {
		t.Fatal("caller changed cached plan")
	}
	write("other/other.go", "package other\nconst Unrelated = 2\n")
	compare("unrelated", Checked, true, 2)
	write("example_test.go", strings.Replace(src, "RuleLocal", "RuleRenamed", 1))
	renamed := compare("rename", Checked, false, 2)
	if !strings.HasSuffix(renamed.Manifest[1].Program, ".RuleRenamed") {
		t.Fatal("stale origin")
	}
	path := filepath.Join(dir, "dep/dep.go")
	info, err := os.Stat(path)
	if err != nil {
		t.Fatal(err)
	}
	write("dep/dep.go", strings.Replace(helper, "x+y", "x-y", 1))
	if err := os.Chtimes(path, info.ModTime(), info.ModTime()); err != nil {
		t.Fatal(err)
	}
	compare("import", Unresolved, false, 1)
	compare("repeat", Unresolved, true, 1)
}

func TestSessionKeys(t *testing.T) {
	s := callerSelection(t)
	manifest, k, err := snapshot(s)
	if err != nil {
		t.Fatal(err)
	}
	different := func() {
		t.Helper()
		next, err := keyFor(s, s.Dir, manifest)
		if err != nil || next == k {
			t.Fatal("stale key", err)
		}
	}
	s.Run = regexp.MustCompile("RuleFirst")
	different()
	s.Run = nil
	s.Contracts[0].Label = "changed"
	different()
	s.Contracts[0].Label = "inputs"
	s.Contracts[0].Predicate = predicate(t, 1)
	different()
	s.Contracts[0].Predicate = predicate(t, 0)
	s.Patterns[0] = "./..."
	different()
	s.Patterns[0] = "."
	// A changed toolchain or platform is captured by the content-based
	// evidence digest, even when the program itself has no target-sized ints.
	for _, change := range []func(){
		func() { manifest.GoVersion = "different" },
		func() { manifest.GOARCH = "different" },
		func() { manifest.BuildContext = "different" },
	} {
		prior := manifest
		change()
		if manifest.Matches(prior.Digest) {
			t.Fatal("stale evidence identity")
		}
		manifest = prior
	}
	t.Run("flags", func(t *testing.T) {
		t.Setenv("GOFLAGS", "-tags=session_test")
		if err := validateSnapshot(s, k); !errors.Is(err, ErrInvalid) {
			t.Fatal(err)
		}
	})
	arch := "386"
	if manifest.GOARCH == arch {
		arch = "amd64"
	}
	t.Setenv("GOOS", "linux")
	t.Setenv("CGO_ENABLED", "0")
	t.Setenv("GOARCH", arch)
	if err := validateSnapshot(s, k); !errors.Is(err, ErrInvalid) {
		t.Fatal(err)
	}
}

func TestSessionBound(t *testing.T) {
	var session Session
	for i := 0; i <= len(session.entries); i++ {
		session.store(analysisKey{byte(i)}, new(condition.Plan))
	}
	if session.lookup(analysisKey{}) != nil || session.lookup(analysisKey{1}) == nil {
		t.Fatal("unbounded or premature eviction")
	}
	var wg sync.WaitGroup
	for i := range 8 {
		wg.Go(func() {
			p := new(condition.Plan)
			for j := range 256 {
				k := analysisKey{byte(i + 10), byte(j)}
				session.store(k, p)
				if got := session.lookup(k); got != nil && got != p {
					t.Error("wrong plan")
				}
			}
		})
	}
	wg.Wait()
}

func TestSessionConcurrentEdit(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX Go wrapper")
	}
	s := callerSelection(t)
	opts := Options{Session: new(Session), Policy: engine.RequireNative, Budget: 2 * time.Minute}
	if r, err := Verify(t.Context(), s, opts); err != nil || r.Decision != Checked {
		t.Fatal(r, err)
	}
	// Force an edit at the second graph enumeration, after checking the
	// warm plan but before reporting. Avoid racy sleeps or a test hook.
	dir := t.TempDir()
	goExe, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("REAL_GO", goExe)
	t.Setenv("MARK", filepath.Join(dir, "marker"))
	t.Setenv("EDIT_TARGET", filepath.Join(s.Dir, "added_test.go"))
	script := `#!/bin/sh
set -eu
if [ "$1" = list ]; then
 if [ -e "$MARK" ]; then
  echo 'package caller
func RuleNew(x bool) bool {return x}' > "$EDIT_TARGET"
 else
  : > "$MARK"
 fi
fi
exec "$REAL_GO" "$@"
`
	if err := os.WriteFile(filepath.Join(dir, "go"), []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir+string(os.PathListSeparator)+os.Getenv("PATH"))
	r, m, err := VerifySnapshot(t.Context(), s, opts)
	if !r.AnalysisReused || !errors.Is(err, ErrInvalid) || r.Decision != Invalid || m.Digest != "" {
		t.Fatalf("drift: %+v %v", r, err)
	}
}
