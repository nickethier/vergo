// Package lean finds the Lean toolchain that Vergo runs, and installs it.
package lean

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/pkg/shared/home"
)

const (
	// Version is the only Lean release that Vergo runs.
	Version = "4.22.0"
	// Toolchain is the name that elan uses for Version.
	Toolchain = "leanprover/lean4:v" + Version
)

// Dir is where Vergo installs Version.
func Dir() (string, error) {
	root, err := home.Dir()
	if err != nil {
		return "", err
	}
	return filepath.Join(root, "lean-"+Version), nil
}

// Command names the lean executable to run: the one that Vergo installed, if
// there is one, and otherwise the one on PATH.
func Command() string {
	if dir, err := Dir(); err == nil {
		path := filepath.Join(dir, "bin", "lean")
		if st, err := os.Stat(path); err == nil && st.Mode().IsRegular() {
			return path
		}
	}
	return "lean"
}

// ErrMissingToolchain means elan would download Lean on first use.
var ErrMissingToolchain = errors.New("elan does not have Lean " + Version)

// Resolve selects the executable once for a project, including its version
// query. A launcher must already have the pinned toolchain on disk.
func Resolve(ctx context.Context) (string, error) {
	return ResolveFor(ctx, "")
}

// ResolveFor also runs the elan preflight in the selected environment.
func ResolveFor(ctx context.Context, platform gotarget.Platform) (string, error) {
	path, err := exec.LookPath(Command())
	if err != nil {
		return "", err
	}
	if err := checkElan(ctx, path, platform); err != nil {
		return "", err
	}
	return path, nil
}

func checkElan(ctx context.Context, path string, platform gotarget.Platform) error {
	launcher, err := os.Stat(path)
	if err != nil {
		return err
	}
	// The launcher is elan itself under another name.
	elan := filepath.Join(filepath.Dir(path), "elan")
	if st, err := os.Stat(elan); err != nil || !os.SameFile(launcher, st) {
		return nil
	}
	ctx, cancel := context.WithTimeout(ctx, 10*time.Second)
	defer cancel()
	cmd := exec.CommandContext(ctx, elan, "toolchain", "list")
	cmd.Env = EnvironmentFor(platform)
	out, err := cmd.Output()
	if ctx.Err() != nil {
		return ctx.Err()
	}
	if err != nil {
		return fmt.Errorf("list installed elan toolchains: %w", err)
	}
	if !slices.Contains(strings.Fields(string(out)), Toolchain) {
		return ErrMissingToolchain
	}
	return nil
}

// Environment restricts Lean imports to the pinned toolchain and the
// caller's working directory. Keep unrelated settings such as ELAN_HOME.
func Environment() []string { return EnvironmentFor("") }

// EnvironmentFor preserves the selected build target in the pinned Lean environment.
func EnvironmentFor(platform gotarget.Platform) []string {
	env := []string{"ELAN_TOOLCHAIN=" + Toolchain, "LEAN_PATH=."}
	for _, v := range platform.Environ() {
		if !strings.HasPrefix(v, "LEAN") && !strings.HasPrefix(v, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(v, "PWD=") {
			env = append(env, v)
		}
	}
	return env
}

// MatchesVersion checks the version line, ignoring launcher notices.
func MatchesVersion(output string) bool {
	for line := range strings.Lines(output) {
		if strings.HasPrefix(line, "Lean (version ") {
			return strings.HasPrefix(line, "Lean (version "+Version+",")
		}
	}
	return false
}
