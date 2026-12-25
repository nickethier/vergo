package lean

import (
	"archive/tar"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/klauspost/compress/zstd"
)

const fakeLean = "#!/bin/sh\necho 'Lean (version 4.22.0, test)'\n"

func pack(t *testing.T, headers ...tar.Header) []byte {
	t.Helper()
	var b bytes.Buffer
	z, err := zstd.NewWriter(&b)
	if err != nil {
		t.Fatal(err)
	}
	w := tar.NewWriter(z)
	for _, h := range headers {
		// Uname carries the content of a file.
		body := h.Uname
		h.Uname, h.Size = "", int64(len(body))
		if err := w.WriteHeader(&h); err != nil {
			t.Fatal(err)
		}
		if _, err := w.Write([]byte(body)); err != nil {
			t.Fatal(err)
		}
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	if err := z.Close(); err != nil {
		t.Fatal(err)
	}
	return b.Bytes()
}

func serve(t *testing.T, data []byte) Release {
	t.Helper()
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) { w.Write(data) }))
	t.Cleanup(s.Close)
	sum := sha256.Sum256(data)
	return Release{URL: s.URL, Size: int64(len(data)), SHA256: hex.EncodeToString(sum[:])}
}

func TestInstall(t *testing.T) {
	good := pack(t,
		tar.Header{Name: "lean-4.22.0-test/", Typeflag: tar.TypeDir, Mode: 0755},
		tar.Header{Name: "lean-4.22.0-test/bin/lean", Typeflag: tar.TypeReg, Mode: 0755, Uname: fakeLean},
		tar.Header{Name: "lean-4.22.0-test/lib/a.so", Typeflag: tar.TypeSymlink, Linkname: "a.so.1"},
		tar.Header{Name: "lean-4.22.0-test/lib/a.so.1", Typeflag: tar.TypeReg, Mode: 0644, Uname: "library"},
	)
	bin := func(script string) []byte {
		return pack(t, tar.Header{Name: "x/bin/lean", Typeflag: tar.TypeReg, Mode: 0755, Uname: script})
	}
	tests := []struct {
		name string
		data []byte
		edit func(*Release)
		want string
	}{
		{"good", good, nil, ""},
		{"wrong digest", good, func(r *Release) { r.SHA256 = strings.Repeat("0", 64) }, "checksum is wrong"},
		{"too long", good, func(r *Release) { r.Size-- }, "size is wrong"},
		{"too short", good, func(r *Release) { r.Size++ }, "size is wrong"},
		{"missing", good, func(r *Release) { r.URL = "http://127.0.0.1:1/" }, "download"},
		{"outside", pack(t, tar.Header{Name: "x/../../evil", Typeflag: tar.TypeReg, Mode: 0644, Uname: "x"}), nil, "unpack Lean"},
		{"through a link", pack(t,
			tar.Header{Name: "x/up", Typeflag: tar.TypeSymlink, Linkname: "../.."},
			tar.Header{Name: "x/up/evil", Typeflag: tar.TypeReg, Mode: 0644, Uname: "x"}), nil, "unpack Lean"},
		{"does not run", bin("#!/bin/sh\nexit 3\n"), nil, "does not run"},
		{"other version", bin("#!/bin/sh\necho 'Lean (version 4.9.0, test)'\n"), nil, "is not 4.22.0"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			home := filepath.Join(t.TempDir(), "home")
			t.Setenv("VERGO_HOME", home)
			dir, err := Dir()
			if err != nil {
				t.Fatal(err)
			}
			r := serve(t, test.data)
			if test.edit != nil {
				test.edit(&r)
			}
			var last int64
			err = r.Install(t.Context(), dir, func(n int64) { last = n })
			left, _ := os.ReadDir(home)
			if test.want != "" {
				if err == nil || !strings.Contains(err.Error(), test.want) {
					t.Fatalf("got %v, want %q", err, test.want)
				}
				if len(left) != 0 || Command() != "lean" {
					t.Fatalf("left behind %v", left)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if len(left) != 1 || Command() != filepath.Join(dir, "bin", "lean") || last != r.Size {
				t.Fatalf("got %v, %s, %d", left, Command(), last)
			}
			if b, err := os.ReadFile(filepath.Join(dir, "lib", "a.so")); err != nil || string(b) != "library" {
				t.Fatalf("link: %q %v", b, err)
			}
			// A second install must not replace the first.
			before, err := os.Stat(dir)
			if err != nil {
				t.Fatal(err)
			}
			if err := r.Install(t.Context(), dir, nil); err != nil {
				t.Fatal("a second install failed:", err)
			}
			if after, err := os.Stat(dir); err != nil || !os.SameFile(before, after) {
				t.Fatal("replaced an installed Lean", err)
			}
			// One that does not work is the user's to remove.
			if err := os.WriteFile(filepath.Join(dir, "bin", "lean"), []byte("#!/bin/sh\nexit 3\n"), 0755); err != nil {
				t.Fatal(err)
			}
			if err := r.Install(t.Context(), dir, nil); err == nil {
				t.Fatal("replaced a damaged Lean")
			}
			if left, _ := os.ReadDir(home); len(left) != 1 {
				t.Fatalf("left behind %v", left)
			}
		})
	}
	t.Run("cancelled", func(t *testing.T) {
		home := t.TempDir()
		ctx, cancel := context.WithCancel(t.Context())
		err := serve(t, good).Install(ctx, filepath.Join(home, "lean"), func(int64) { cancel() })
		if left, _ := os.ReadDir(home); err == nil || len(left) != 0 {
			t.Fatalf("got %v and %v", err, left)
		}
	})
}

func TestReleases(t *testing.T) {
	// The platforms in scripts/build-release.sh.
	for _, platform := range []string{"linux/amd64", "linux/arm64", "darwin/amd64", "darwin/arm64"} {
		r, ok := ReleaseFor(platform)
		if digest, err := hex.DecodeString(r.SHA256); !ok || err != nil || len(digest) != sha256.Size || r.Size < 3e8 || r.Unpacked < r.Size || !strings.HasPrefix(r.URL, "https://") {
			t.Errorf("%s: %+v", platform, r)
		}
	}
}

func TestHomeMustBeAbsolute(t *testing.T) {
	t.Setenv("VERGO_HOME", "tools")
	if _, err := Home(); err == nil || Command() != "lean" {
		t.Fatal("accepted a relative VERGO_HOME")
	}
}

func TestElanWouldDownload(t *testing.T) {
	bin := t.TempDir()
	elan, lean := filepath.Join(bin, "elan"), filepath.Join(bin, "lean")
	list := func(toolchains string) {
		t.Helper()
		// Anything but a listing would be the download.
		script := "#!/bin/sh\n[ \"$1 $2\" = 'toolchain list' ] || exit 9\necho '" + toolchains + "'\n"
		if err := os.WriteFile(elan, []byte(script), 0755); err != nil {
			t.Fatal(err)
		}
	}
	list("leanprover/lean4:v4.9.0 (default)")
	if ElanWouldDownload(lean) {
		t.Error("no launcher")
	}
	if err := os.WriteFile(lean, []byte(fakeLean), 0755); err != nil {
		t.Fatal(err)
	}
	if ElanWouldDownload(lean) {
		t.Error("a real Lean next to elan")
	}
	if err := os.Remove(lean); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink("elan", lean); err != nil {
		t.Fatal(err)
	}
	if !ElanWouldDownload(lean) {
		t.Error("elan without the toolchain")
	}
	list("leanprover/lean4:v4.9.0 (default)\n" + Toolchain)
	if ElanWouldDownload(lean) {
		t.Error("elan with the toolchain")
	}
}
