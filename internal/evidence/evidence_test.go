package evidence

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func write(t *testing.T, dir, name, text string) {
	t.Helper()
	path := filepath.Join(dir, name)
	if err := os.MkdirAll(filepath.Dir(path), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte(text), 0644); err != nil {
		t.Fatal(err)
	}
}

func fixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	t.Setenv("GOPROXY", "off")
	write(t, dir, "go.mod", "module example.org/root\n\ngo 1.22\n\nrequire example.org/dep v0.0.0\nreplace example.org/dep => ./dep\n")
	write(t, dir, "root.go", "package root\nimport \"example.org/dep\"\nconst V = dep.N\n")
	write(t, dir, "dep/go.mod", "module example.org/dep\n\ngo 1.22\n")
	write(t, dir, "dep/dep.go", "package dep\nconst N = 3\n")
	return dir
}

func get(t *testing.T, dir string) Manifest {
	t.Helper()
	got, err := Collect(dir, ".")
	if err != nil {
		t.Fatal(err)
	}
	if len(got.Digest) != 64 || len(got.Targets) != 1 || got.Targets[0] != "example.org/root" {
		t.Fatalf("bad target or digest: %+v", got)
	}
	body, err := json.Marshal(got)
	if err != nil {
		t.Fatal(err)
	}
	for _, secret := range []string{dir, "SECRET_VALUE"} {
		if strings.Contains(string(body), secret) {
			t.Fatalf("manifest leaked %q", secret)
		}
	}
	return got
}

func TestClosure(t *testing.T) {
	d := fixture(t)
	initial := get(t, d)
	if got := get(t, fixture(t)); got.Digest != initial.Digest {
		t.Fatal("manifest depends on checkout location")
	}
	write(t, d, "ignored_test.go", "package root\n")
	write(t, d, "inactive.go", "//go:build absent\n\npackage root\n")
	if get(t, d).Digest != initial.Digest {
		t.Fatal("inactive file affected the digest")
	}
	prev := initial.Digest
	for _, tc := range []struct{ name, content string }{
		{"root.go", "package root\nimport \"example.org/dep\"\nconst V = dep.N + 1\n"},
		{"dep/dep.go", "package dep\nconst N = 4\n"},
		{"dep/go.mod", "module example.org/dep\n\ngo 1.22\n// changed\n"},
		{"go.sum", ""},
	} {
		write(t, d, tc.name, tc.content)
		next := get(t, d)
		if next.Digest == prev {
			t.Errorf("missed %s", tc.name)
		}
		prev = next.Digest
	}
}

func TestContext(t *testing.T) {
	d := fixture(t)
	before := get(t, d)
	t.Setenv("GOFLAGS", "-tags=SECRET_VALUE")
	flagged := get(t, d)
	if before.Digest == flagged.Digest {
		t.Fatal("flags ignored")
	}
	t.Setenv("GOARCH", "386")
	t.Setenv("GOOS", "linux")
	t.Setenv("CGO_ENABLED", "0")
	cross := get(t, d)
	if cross.GOARCH != "386" || cross.GOOS != "linux" {
		t.Fatal("target ignored")
	}
	t.Setenv("GOWORK", filepath.Join(d, "go.work"))
	write(t, d, "go.work", "go 1.22\nuse .\n")
	work := get(t, d)
	if work.GOWORK != "active" || work.Digest == cross.Digest {
		t.Fatal("workspace ignored")
	}
	write(t, d, "go.work", "go 1.22\nuse .\n// changed\n")
	if get(t, d).Digest == work.Digest {
		t.Fatal("workspace edit ignored")
	}
}

func TestEmbeddedInput(t *testing.T) {
	d := fixture(t)
	write(t, d, "embed.go", "package root\nimport _ \"embed\"\n//go:embed data.txt\nvar text string\n")
	write(t, d, "data.txt", "a")
	before := get(t, d)
	write(t, d, "data.txt", "b")
	if get(t, d).Digest == before.Digest {
		t.Fatal("embedded resource ignored")
	}
}

func TestFailClosed(t *testing.T) {
	d := fixture(t)
	for _, pattern := range []string{"./missing/...", "-test", "root.go"} {
		if _, err := Collect(d, pattern); err == nil {
			t.Errorf("accepted %q", pattern)
		}
	}
	t.Setenv("GOFLAGS", "-overlay=SECRET_VALUE")
	if _, err := Collect(d, "."); err == nil || strings.Contains(err.Error(), "SECRET_VALUE") {
		t.Fatal("overlay should be rejected without echoing flags")
	}
}

func TestManifestMatches(t *testing.T) {
	m := get(t, fixture(t))
	want := m.Digest
	if !m.Matches(want) || m.Matches("unrelated") {
		t.Fatal("expected the collected fingerprint alone to match")
	}
	delete(m.Files, "package/example.org/dep/dep.go")
	if m.Matches(want) {
		t.Fatal("accepted a missing dependency with the original digest")
	}
}

// Go has other words for a module that go.work leaves out if a listed module is
// around it.
func TestOutsideWorkspace(t *testing.T) {
	for _, use := range []string{"./listed", "."} {
		dir := t.TempDir()
		write(t, dir, "go.work", "go 1.26.0\n\nuse "+use+"\n")
		write(t, dir, filepath.Join(use, "go.mod"), "module example.org/listed\n\ngo 1.26.0\n")
		write(t, dir, filepath.Join(use, "p.go"), "package listed\n")
		write(t, dir, "left/go.mod", "module example.org/left\n\ngo 1.26.0\n")
		write(t, dir, "left/service/p.go", "package service\n")
		left := filepath.Join(dir, "left")
		t.Setenv("GOWORK", "")
		if _, err := CollectTest(left, "./service", false); err == nil || !strings.Contains(err.Error(), "go work use .") || strings.Contains(err.Error(), dir) {
			t.Errorf("use %s: %v", use, err)
		}
		t.Setenv("GOWORK", "off")
		if _, err := CollectTest(left, "./service", false); err != nil {
			t.Error(err)
		}
	}
}
