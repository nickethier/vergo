package lean

import (
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/klauspost/compress/zstd"
	"github.com/nickethier/vergo/internal/install"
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
// which must not exist. It keeps the promises of install.Into. The progress
// function gets the number of bytes downloaded so far.
func (r Release) Install(ctx context.Context, dir string, progress func(int64)) error {
	const name = "lean.tar.zst"
	return install.Into(dir, install.Steps{
		Fetch: func(work string) error {
			file := install.File{URL: r.URL, Size: r.Size, SHA256: r.SHA256}
			return file.Download(ctx, filepath.Join(work, name), 0600, progress)
		},
		Build: func(work, dir string) error {
			if err := unpack(ctx, filepath.Join(work, name), dir); err != nil {
				return fmt.Errorf("unpack Lean: %w", err)
			}
			return nil
		},
		Check: func(dir string) error {
			if err := runs(ctx, dir); err != nil {
				return fmt.Errorf("the downloaded Lean %w", err)
			}
			return nil
		},
	})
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

func unpack(ctx context.Context, path, dir string) error {
	archive, err := os.Open(path)
	if err != nil {
		return err
	}
	defer archive.Close()
	z, err := zstd.NewReader(archive)
	if err != nil {
		return err
	}
	defer z.Close()
	return install.Untar(ctx, z, dir, true)
}
