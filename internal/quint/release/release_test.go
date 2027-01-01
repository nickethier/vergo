package release

import (
	"archive/tar"
	"bytes"
	"compress/gzip"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/install"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

const (
	fakeCLI = "#!/bin/sh\necho 0.35.0\n"
	fakeRun = "#!/bin/sh\n[ \"$1\" = --help ]\n"
)

func pack(t *testing.T, name, body string) string {
	t.Helper()
	var b bytes.Buffer
	z := gzip.NewWriter(&b)
	w := tar.NewWriter(z)
	if err := w.WriteHeader(&tar.Header{Name: name, Typeflag: tar.TypeReg, Mode: 0755, Size: int64(len(body))}); err != nil {
		t.Fatal(err)
	}
	if _, err := w.Write([]byte(body)); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	if err := z.Close(); err != nil {
		t.Fatal(err)
	}
	return b.String()
}

func serve(t *testing.T, cli, evaluator string) Release {
	t.Helper()
	file := func(data string) install.File {
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) { w.Write([]byte(data)) }))
		t.Cleanup(s.Close)
		sum := sha256.Sum256([]byte(data))
		return install.File{URL: s.URL, Size: int64(len(data)), SHA256: hex.EncodeToString(sum[:])}
	}
	return Release{CLI: file(cli), Evaluator: file(evaluator)}
}

func TestInstall(t *testing.T) {
	good := pack(t, "quint_evaluator", fakeRun)
	for _, test := range []struct {
		name, cli, evaluator string
		edit                 func(*Release)
		want                 string
	}{
		{"good", fakeCLI, good, nil, ""},
		{"wrong CLI digest", fakeCLI, good, func(r *Release) { r.CLI.SHA256 = strings.Repeat("0", 64) }, "checksum is wrong"},
		{"wrong evaluator digest", fakeCLI, good, func(r *Release) { r.Evaluator.SHA256 = strings.Repeat("0", 64) }, "checksum is wrong"},
		{"too long", fakeCLI, good, func(r *Release) { r.CLI.Size-- }, "size is wrong"},
		{"missing", fakeCLI, good, func(r *Release) { r.Evaluator.URL = "http://127.0.0.1:1/" }, "download"},
		{"outside", fakeCLI, pack(t, "../../evil", "x"), nil, "unpack the Quint evaluator"},
		{"no evaluator", fakeCLI, pack(t, "other", fakeRun), nil, "evaluator does not work"},
		{"evaluator does not run", fakeCLI, pack(t, "quint_evaluator", "#!/bin/sh\nexit 3\n"), nil, "evaluator does not work"},
		{"CLI does not run", "#!/bin/sh\nexit 3\n", good, nil, "Quint does not work"},
		{"other version", "#!/bin/sh\necho 0.35.1\n", good, nil, "Quint is not 0.35.0"},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := filepath.Join(t.TempDir(), "home")
			t.Setenv("VERGO_HOME", root)
			dir, err := quint.Bundled()
			if err != nil {
				t.Fatal(err)
			}
			r := serve(t, test.cli, test.evaluator)
			if test.edit != nil {
				test.edit(&r)
			}
			var last int64
			err = r.Install(t.Context(), dir, func(n int64) {
				if n < last {
					t.Errorf("progress went from %d back to %d", last, n)
				}
				last = n
			})
			left, _ := os.ReadDir(root)
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) || len(left) != 0 {
					t.Fatalf("got %v, want %q, left %v", err, test.want, left)
				}
				return
			}
			if err != nil || len(left) != 1 || last != r.Size() {
				t.Fatalf("%v, left %v, progress %d", err, left, last)
			}
			// A second install must not replace the first, even a damaged one.
			if err := r.Install(t.Context(), dir, nil); err != nil {
				t.Fatal("a second install failed:", err)
			}
			if err := os.Remove(quint.Evaluator(dir)); err != nil {
				t.Fatal(err)
			}
			if err := r.Install(t.Context(), dir, nil); err == nil {
				t.Fatal("replaced a damaged Quint")
			}
			if left, _ := os.ReadDir(root); len(left) != 1 {
				t.Fatalf("left behind %v", left)
			}
		})
	}
	t.Run("cancelled", func(t *testing.T) {
		root := t.TempDir()
		ctx, cancel := context.WithCancel(t.Context())
		err := serve(t, fakeCLI, good).Install(ctx, filepath.Join(root, "quint"), func(int64) { cancel() })
		if left, _ := os.ReadDir(root); err == nil || len(left) != 0 {
			t.Fatalf("got %v and %v", err, left)
		}
	})
}

func TestInstallGoint(t *testing.T) {
	const fake = "#!/bin/sh\necho goint 0.4.0\n"
	for _, test := range []struct {
		name, archive string
		edit          func(*Goint)
		want          string
	}{
		{"good", pack(t, "goint", fake), nil, ""},
		{"wrong digest", pack(t, "goint", fake), func(g *Goint) { g.SHA256 = strings.Repeat("0", 64) }, "checksum is wrong"},
		{"outside", pack(t, "../../evil", "x"), nil, "unpack goint"},
		{"no program", pack(t, "other", fake), nil, "goint does not work"},
		{"other version", pack(t, "goint", "#!/bin/sh\necho goint 0.5.0\n"), nil, "unsupported goint version"},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := filepath.Join(t.TempDir(), "home")
			t.Setenv("VERGO_HOME", root)
			dir, err := quint.BundledGoint()
			if err != nil {
				t.Fatal(err)
			}
			g := Goint{File: serve(t, test.archive, "").CLI}
			if test.edit != nil {
				test.edit(&g)
			}
			err = g.Install(t.Context(), dir, nil)
			left, _ := os.ReadDir(root)
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) || len(left) != 0 {
					t.Fatalf("got %v, want %q, left %v", err, test.want, left)
				}
				return
			}
			if err != nil || len(left) != 1 {
				t.Fatalf("%v, left %v", err, left)
			}
			if _, err := quint.BundledGointRunner(dir).Version(t.Context()); err != nil {
				t.Error(err)
			}
		})
	}
}

func TestReleases(t *testing.T) {
	// The platforms in scripts/build-release.sh.
	for _, platform := range []string{"linux/amd64", "linux/arm64", "darwin/amd64", "darwin/arm64"} {
		if g, ok := GointFor(platform); !ok || len(g.SHA256) != 64 || g.Size < 1e6 || g.Unpacked < g.Size || !strings.Contains(g.URL, strings.Replace(platform, "/", "_", 1)) {
			t.Errorf("goint on %s: %+v", platform, g)
		}
		r, ok := For(platform)
		for _, f := range []install.File{r.CLI, r.Evaluator} {
			if digest, err := hex.DecodeString(f.SHA256); !ok || err != nil || len(digest) != sha256.Size || f.Size < 9e5 || !strings.HasPrefix(f.URL, "https://") {
				t.Errorf("%s: %+v", platform, f)
			}
		}
		if r.Unpacked < r.Size() {
			t.Errorf("%s: %d bytes on disk", platform, r.Unpacked)
		}
	}
	if _, ok := For("windows/amd64"); ok {
		t.Error("an untested platform")
	}
}
