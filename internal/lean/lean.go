// Package lean finds the Lean toolchain that Vergo runs, and installs it.
package lean

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"
)

const (
	// Version is the only Lean release that Vergo runs.
	Version = "4.22.0"
	// Toolchain is the name that elan uses for Version.
	Toolchain = "leanprover/lean4:v" + Version
)

// Home is the directory where Vergo keeps its own tools: $VERGO_HOME, or
// .vergo in the user's home directory.
func Home() (string, error) {
	if home := os.Getenv("VERGO_HOME"); home != "" {
		if !filepath.IsAbs(home) {
			return "", errors.New("VERGO_HOME must be an absolute path")
		}
		return filepath.Clean(home), nil
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(home, ".vergo"), nil
}

// Dir is where Vergo installs Version.
func Dir() (string, error) {
	home, err := Home()
	if err != nil {
		return "", err
	}
	return filepath.Join(home, "lean-"+Version), nil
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

// ElanWouldDownload reports whether path is elan's launcher and elan lacks
// Toolchain. Running the launcher would then start a large download without
// asking, so callers must not run it.
func ElanWouldDownload(path string) bool {
	launcher, err := os.Stat(path)
	if err != nil {
		return false
	}
	// The launcher is elan itself under another name.
	elan := filepath.Join(filepath.Dir(path), "elan")
	if st, err := os.Stat(elan); err != nil || !os.SameFile(launcher, st) {
		return false
	}
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()
	out, err := exec.CommandContext(ctx, elan, "toolchain", "list").Output()
	return err == nil && !slices.Contains(strings.Fields(string(out)), Toolchain)
}
