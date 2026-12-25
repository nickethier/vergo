package lean

import (
	"archive/tar"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/klauspost/compress/zstd"
)

// Release is an archive of Version for one platform.
type Release struct {
	URL    string
	Size   int64
	SHA256 string
	// Unpacked is the approximate size of the installed files.
	Unpacked int64
}

const releaseURL = "https://github.com/leanprover/lean4/releases/download/v" + Version + "/lean-" + Version + "-"

// The digests pin the archives, so a changed or damaged download is refused.
// docs/setup.md says how to compare them with GitHub's.
var releases = map[string]Release{
	"linux/amd64": {
		URL:      releaseURL + "linux.tar.zst",
		Size:     394335390,
		SHA256:   "85097a4d659fe388193a5efb0c413b880e101f1290cc41d00eb60847b18f064e",
		Unpacked: 1_951_283_079,
	},
	"linux/arm64": {
		URL:      releaseURL + "linux_aarch64.tar.zst",
		Size:     393209059,
		SHA256:   "227e743ef12efecdfc3936a03e21aa2b94e336025041125e003814db64001d94",
		Unpacked: 1_969_799_490,
	},
	"darwin/amd64": {
		URL:      releaseURL + "darwin.tar.zst",
		Size:     387423251,
		SHA256:   "764bc42a7e0dfa5af641c97e048a89fba94d1489afd6c3ed7b0134261723adc0",
		Unpacked: 1_888_959_595,
	},
	"darwin/arm64": {
		URL:      releaseURL + "darwin_aarch64.tar.zst",
		Size:     381005836,
		SHA256:   "84b21a78dc2d3b08b235178faeee4da5c650dad5a9fcafb121022a697d6c56e2",
		Unpacked: 1_860_173_265,
	},
}

// ReleaseFor returns the archive for a Go platform such as linux/amd64.
func ReleaseFor(platform string) (Release, bool) {
	r, ok := releases[platform]
	return r, ok
}

// Install downloads r, checks it against its digest and unpacks it to dir,
// which must not exist. It replaces nothing: dir appears only once the new
// Lean has run, and a failed or cancelled install leaves no files behind.
// If another install puts a working Lean in dir in the meantime, that one stays.
// The progress function gets the number of bytes downloaded so far.
func (r Release) Install(ctx context.Context, dir string, progress func(int64)) (err error) {
	if err := os.MkdirAll(filepath.Dir(dir), 0755); err != nil {
		return err
	}
	// The same file system is needed for the final rename.
	work, err := os.MkdirTemp(filepath.Dir(dir), ".installing-*")
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, os.RemoveAll(work)) }()

	archive, err := os.Create(filepath.Join(work, "lean.tar.zst"))
	if err != nil {
		return err
	}
	defer archive.Close()
	if err := r.download(ctx, archive, progress); err != nil {
		return fmt.Errorf("download %s: %w", r.URL, err)
	}
	if runs(ctx, dir) == nil {
		return nil
	}
	if _, err := archive.Seek(0, io.SeekStart); err != nil {
		return err
	}
	unpacked := filepath.Join(work, "lean")
	if err := os.Mkdir(unpacked, 0755); err != nil {
		return err
	}
	if err := unpack(ctx, archive, unpacked); err != nil {
		return fmt.Errorf("unpack Lean: %w", err)
	}
	if err := runs(ctx, unpacked); err != nil {
		return fmt.Errorf("the downloaded Lean %w", err)
	}
	err = os.Rename(unpacked, dir)
	if err != nil && runs(ctx, dir) == nil {
		return nil
	}
	return err
}

// runs checks that the Lean in dir starts and has the right version.
func runs(ctx context.Context, dir string) error {
	cmd := exec.CommandContext(ctx, filepath.Join(dir, "bin", "lean"), "--version")
	cmd.Dir = os.TempDir()
	out, err := cmd.CombinedOutput()
	if err != nil {
		return fmt.Errorf("does not run on this machine: %w\n%s", err, out)
	}
	if !strings.Contains(string(out), "version "+Version+",") {
		return fmt.Errorf("is not %s: %s", Version, out)
	}
	return nil
}

func (r Release) download(ctx context.Context, w io.Writer, progress func(int64)) error {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, r.URL, nil)
	if err != nil {
		return err
	}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return err
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return errors.New(resp.Status)
	}
	sum := sha256.New()
	// One byte more than expected is enough to notice a longer file.
	n, err := io.Copy(io.MultiWriter(w, sum, &counter{report: progress}), io.LimitReader(resp.Body, r.Size+1))
	if err != nil {
		return err
	}
	if n != r.Size {
		return fmt.Errorf("the size is wrong, so nothing was installed: expected %d bytes, got %d", r.Size, n)
	}
	if got := hex.EncodeToString(sum.Sum(nil)); got != r.SHA256 {
		return fmt.Errorf("the checksum is wrong, so nothing was installed: expected SHA-256 %s, got %s", r.SHA256, got)
	}
	return nil
}

type counter struct {
	n      int64
	report func(int64)
}

func (c *counter) Write(b []byte) (int, error) {
	c.n += int64(len(b))
	if c.report != nil {
		c.report(c.n)
	}
	return len(b), nil
}

// unpack writes a tar.zst archive to dir without its top directory. The root
// refuses to write outside dir.
func unpack(ctx context.Context, archive io.Reader, dir string) error {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return err
	}
	defer root.Close()
	z, err := zstd.NewReader(archive)
	if err != nil {
		return err
	}
	defer z.Close()
	for t := tar.NewReader(z); ; {
		if err := ctx.Err(); err != nil {
			return err
		}
		h, err := t.Next()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		_, name, _ := strings.Cut(strings.TrimPrefix(h.Name, "./"), "/")
		name = strings.TrimSuffix(name, "/")
		if name == "" {
			continue
		}
		if err := root.MkdirAll(filepath.Dir(name), 0755); err != nil {
			return err
		}
		switch h.Typeflag {
		case tar.TypeDir:
			err = root.MkdirAll(name, 0755)
		case tar.TypeSymlink:
			err = root.Symlink(h.Linkname, name)
		case tar.TypeReg:
			err = writeFile(root, name, h.FileInfo().Mode().Perm()&0755|0600, t)
		default:
			err = fmt.Errorf("%s has an unexpected type %q", h.Name, h.Typeflag)
		}
		if err != nil {
			return err
		}
	}
}

func writeFile(root *os.Root, name string, mode os.FileMode, r io.Reader) error {
	f, err := root.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, mode)
	if err != nil {
		return err
	}
	_, err = io.Copy(f, r)
	return errors.Join(err, f.Close())
}
