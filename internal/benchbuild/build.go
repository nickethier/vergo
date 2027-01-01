// Package benchbuild builds the Vergo binaries used by the coverage benchmarks.
package benchbuild

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
)

// Build uses only the checkout's workspace, which links the matching pkg
// module. Revisions before go.work must not pick up a parent workspace.
func Build(dir, output string) error {
	work, err := filepath.Abs(filepath.Join(dir, "go.work"))
	if err != nil {
		return err
	}
	if _, err := os.Stat(work); errors.Is(err, os.ErrNotExist) {
		work = "off"
	} else if err != nil {
		return err
	}
	cmd := exec.Command("go", "build", "-o", output, "./cmd/vergo")
	cmd.Dir = dir
	cmd.Env = append(cmd.Environ(), "GOWORK="+work)
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build Vergo in %s: %w\n%s", dir, err, out)
	}
	return nil
}

// Version builds a tag or commit in a temporary detached worktree at dir.
// The caller keeps output outside dir.
func Version(version, dir, output string) error {
	if out, err := exec.Command("git", "worktree", "add", "--detach", "--", dir, version).CombinedOutput(); err != nil {
		return fmt.Errorf("check out %s: %w\n%s", version, err, out)
	}
	buildErr := Build(dir, output)
	if out, err := exec.Command("git", "worktree", "remove", "--force", "--", dir).CombinedOutput(); err != nil {
		return errors.Join(buildErr, fmt.Errorf("remove worktree %s: %w\n%s", dir, err, out))
	}
	return buildErr
}
