// Package release installs the Quint CLI, its evaluator and goint for Vergo.
package release

import (
	"compress/gzip"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"

	"github.com/nickethier/vergo/internal/install"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// Release has the files for one platform.
type Release struct {
	// CLI is a single executable that needs no Node.
	CLI install.File
	// Evaluator is a tar.gz archive. Quint would otherwise fetch it at first
	// use through GitHub's rate-limited API.
	Evaluator install.File
	// Unpacked is the approximate size of the installed files.
	Unpacked int64
}

const (
	downloads    = "https://github.com/quint-co/quint/releases/download/"
	cliURL       = downloads + "v" + quint.BundledVersion + "/quint-"
	evaluatorURL = downloads + "evaluator/v" + quint.EvaluatorVersion + "/quint_evaluator-"
)

// docs/setup.md says how to compare the digests with GitHub's.
var releases = map[string]Release{
	"linux/amd64": {
		CLI: install.File{
			URL:    cliURL + "linux-amd64",
			Size:   135268632,
			SHA256: "97168714b661bda7383383f1104e1482d2fc5bda245ac8f49d292c17464c0b39",
		},
		Evaluator: install.File{
			URL:    evaluatorURL + "x86_64-unknown-linux-gnu.tar.gz",
			Size:   981428,
			SHA256: "774020b648a887f511d040fd564a8223c62a996b80f8dc50ea24d8630235be51",
		},
		Unpacked: 137_469_344,
	},
	"linux/arm64": {
		CLI: install.File{
			URL:    cliURL + "linux-arm64",
			Size:   136169752,
			SHA256: "2f0cb3f6715303114b2a36f8c1fbe99bf7163929fd4caea754f5518249bd8ee4",
		},
		Evaluator: install.File{
			URL:    evaluatorURL + "aarch64-unknown-linux-gnu.tar.gz",
			Size:   919640,
			SHA256: "bba4edec6fc51a0491cc54add445b7204819cbcb013bd32222f5e97c00f126ef",
		},
		Unpacked: 138_126_520,
	},
	"darwin/amd64": {
		CLI: install.File{
			URL:    cliURL + "macos-amd64",
			Size:   110822952,
			SHA256: "9c3ad51ef9f7baead8653bfde24d2d14bb8eaef3fd4ca819d462a3d041004bd2",
		},
		Evaluator: install.File{
			URL:    evaluatorURL + "x86_64-apple-darwin.tar.gz",
			Size:   1042441,
			SHA256: "7d0bf5d2955ec1644025c9ff0fa97f4b50c158bf3167c55d0a882a3dee51efbb",
		},
		Unpacked: 113_458_952,
	},
	"darwin/arm64": {
		CLI: install.File{
			URL:    cliURL + "macos-arm64",
			Size:   98674274,
			SHA256: "1d4a83e1a13d6b13a35a8b51a952ab16419e372ee7c3507b69e869abd1b0d7aa",
		},
		Evaluator: install.File{
			URL:    evaluatorURL + "aarch64-apple-darwin.tar.gz",
			Size:   983123,
			SHA256: "cc016a73031f8717f7c7b9f2a54eb21b15d58b2a1f1ee7f1750a225e00a76672",
		},
		Unpacked: 101_185_298,
	},
}

// Goint has goint for one platform.
type Goint struct {
	install.File // A tar.gz archive.
	// Unpacked is the approximate size of the installed files.
	Unpacked int64
}

func gointFile(platform string, size int64, sum string, unpacked int64) Goint {
	return Goint{install.File{
		URL:  "https://github.com/ymmt2005/goint/releases/download/v" + quint.GointVersion + "/goint_" + platform + ".tar.gz",
		Size: size, SHA256: sum,
	}, unpacked}
}

// The digests are those of checksums.txt in the release.
var goints = map[string]Goint{
	"linux/amd64":  gointFile("linux_amd64", 2833984, "dd724a1495f3f7a7126bba3f5e687bf610ba43af3aeb5eb3972696180421996c", 6_741_088),
	"linux/arm64":  gointFile("linux_arm64", 2544616, "49bc19b3763b4740500dd77d2482b6443d8af5c83b1e01921d903c6d86225497", 6_253_664),
	"darwin/amd64": gointFile("darwin_amd64", 2856755, "e49b1a8e1581ab99d264bcfc46f6efeca0a37b46f2c05a5d15681532b223cf5c", 6_832_368),
	"darwin/arm64": gointFile("darwin_arm64", 2621618, "c3ea958987e54acc57ef0f083b743d0f2a43aadc8a96f061d520df61fe028a7b", 6_303_570),
}

// GointFor returns goint for a Go platform such as linux/amd64.
func GointFor(platform string) (Goint, bool) {
	g, ok := goints[platform]
	return g, ok
}

// Install puts goint and its licenses in dir, as Release.Install does.
func (g Goint) Install(ctx context.Context, dir string, progress func(int64)) error {
	const archive = "goint.tar.gz"
	return install.Into(dir, install.Steps{
		Fetch: func(work string) error {
			return g.Download(ctx, filepath.Join(work, archive), 0600, progress)
		},
		Build: func(work, dir string) error {
			if err := os.MkdirAll(dir, 0755); err != nil {
				return err
			}
			if err := unpack(ctx, filepath.Join(work, archive), dir); err != nil {
				return fmt.Errorf("unpack goint: %w", err)
			}
			return nil
		},
		Check: func(dir string) error {
			if _, err := quint.BundledGointRunner(dir).Version(ctx); err != nil {
				return fmt.Errorf("the downloaded goint does not work: %w", err)
			}
			return nil
		},
	})
}

// For returns the release for a Go platform such as linux/amd64.
func For(platform string) (Release, bool) {
	r, ok := releases[platform]
	return r, ok
}

// Size is the number of bytes to download.
func (r Release) Size() int64 { return r.CLI.Size + r.Evaluator.Size }

// Install puts the release in dir, which must not exist. It keeps the promises
// of install.Into. The progress function gets the number of bytes downloaded
// so far, of Size.
func (r Release) Install(ctx context.Context, dir string, progress func(int64)) error {
	const cli, evaluator = "quint", "quint_evaluator.tar.gz"
	return install.Into(dir, install.Steps{
		Fetch: func(work string) error {
			if err := r.CLI.Download(ctx, filepath.Join(work, cli), 0755, progress); err != nil {
				return err
			}
			return r.Evaluator.Download(ctx, filepath.Join(work, evaluator), 0600, func(n int64) {
				if progress != nil {
					progress(r.CLI.Size + n)
				}
			})
		},
		Build: func(work, dir string) error {
			bin, home := quint.BundledRunner(dir).Bin, filepath.Dir(quint.Evaluator(dir))
			if err := errors.Join(os.MkdirAll(filepath.Dir(bin), 0755), os.MkdirAll(home, 0755)); err != nil {
				return err
			}
			if err := unpack(ctx, filepath.Join(work, evaluator), home); err != nil {
				return fmt.Errorf("unpack the Quint evaluator: %w", err)
			}
			return os.Rename(filepath.Join(work, cli), bin)
		},
		Check: func(dir string) error {
			if err := Check(ctx, dir); err != nil {
				return fmt.Errorf("the downloaded %w", err)
			}
			return nil
		},
	})
}

// Check starts both programs in dir.
func Check(ctx context.Context, dir string) error {
	version, err := quint.BundledRunner(dir).Version(ctx)
	if err != nil {
		return fmt.Errorf("Quint does not work: %w", err)
	}
	if version != quint.BundledVersion {
		return fmt.Errorf("Quint is not %s: %s", quint.BundledVersion, version)
	}
	// It has no version option.
	if out, err := exec.CommandContext(ctx, quint.Evaluator(dir), "--help").CombinedOutput(); err != nil {
		return fmt.Errorf("Quint evaluator does not work: %w\n%s", err, out)
	}
	return nil
}

func unpack(ctx context.Context, path, dir string) error {
	archive, err := os.Open(path)
	if err != nil {
		return err
	}
	defer archive.Close()
	z, err := gzip.NewReader(archive)
	if err != nil {
		return err
	}
	return install.Untar(ctx, z, dir, false)
}
