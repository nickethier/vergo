// Package install downloads pinned release files and puts them in place whole.
package install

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
	"path/filepath"
	"strings"
)

// File is a release file. Size and SHA256 pin it, so a changed or damaged
// download is refused.
type File struct {
	URL    string
	Size   int64
	SHA256 string
}

// Steps installs one tool.
type Steps struct {
	// Fetch downloads into work, a temporary directory.
	Fetch func(work string) error
	// Build fills the new directory from work.
	Build func(work, dir string) error
	// Check runs the tool in dir.
	Check func(dir string) error
}

// Into installs to dir, which must not exist. It replaces nothing: dir appears
// only once Check has passed, and a failed or cancelled install leaves no files
// behind. If another install puts a working tool in dir in the meantime, that
// one stays.
func Into(dir string, s Steps) (err error) {
	if err := os.MkdirAll(filepath.Dir(dir), 0755); err != nil {
		return err
	}
	// The same file system is needed for the final rename.
	work, err := os.MkdirTemp(filepath.Dir(dir), ".installing-*")
	if err != nil {
		return err
	}
	defer func() { err = errors.Join(err, os.RemoveAll(work)) }()
	if err := s.Fetch(work); err != nil {
		return err
	}
	if s.Check(dir) == nil {
		return nil
	}
	ready := filepath.Join(work, "ready")
	if err := os.Mkdir(ready, 0755); err != nil {
		return err
	}
	if err := s.Build(work, ready); err != nil {
		return err
	}
	if err := s.Check(ready); err != nil {
		return err
	}
	err = os.Rename(ready, dir)
	if err != nil && s.Check(dir) == nil {
		return nil
	}
	return err
}

// Download writes f to path, which must not exist, and checks it. The progress
// function gets the number of bytes downloaded so far.
func (f File) Download(ctx context.Context, path string, mode os.FileMode, progress func(int64)) error {
	out, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, mode)
	if err != nil {
		return err
	}
	if err := errors.Join(f.copy(ctx, out, progress), out.Close()); err != nil {
		return fmt.Errorf("download %s: %w", f.URL, err)
	}
	return nil
}

func (f File) copy(ctx context.Context, w io.Writer, progress func(int64)) error {
	req, err := http.NewRequestWithContext(ctx, http.MethodGet, f.URL, nil)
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
	n, err := io.Copy(io.MultiWriter(w, sum, &counter{report: progress}), io.LimitReader(resp.Body, f.Size+1))
	if err != nil {
		return err
	}
	if n != f.Size {
		return fmt.Errorf("the size is wrong, so nothing was installed: expected %d bytes, got %d", f.Size, n)
	}
	if got := hex.EncodeToString(sum.Sum(nil)); got != f.SHA256 {
		return fmt.Errorf("the checksum is wrong, so nothing was installed: expected SHA-256 %s, got %s", f.SHA256, got)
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

// Untar writes a tar archive to dir. With strip, it leaves out the archive's
// top directory. The root refuses to write outside dir.
func Untar(ctx context.Context, archive io.Reader, dir string, strip bool) error {
	root, err := os.OpenRoot(dir)
	if err != nil {
		return err
	}
	defer root.Close()
	for t := tar.NewReader(archive); ; {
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
		name := strings.TrimPrefix(h.Name, "./")
		if strip {
			_, name, _ = strings.Cut(name, "/")
		}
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
