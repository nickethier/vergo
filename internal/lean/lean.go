// Package lean finds the Lean toolchain that Vergo runs, and installs it.
package lean

import (
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"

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
