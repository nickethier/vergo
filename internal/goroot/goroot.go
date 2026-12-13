// Package goroot reports the standard-library tree of the go command on PATH.
// Native-replay overlays and direct reads of the standard library must use
// that tree: go run, go list, and the compiler resolve those files from
// `go env GOROOT`.
package goroot

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

// Dir returns the GOROOT of the go command on PATH.
func Dir(t *testing.T) string {
	t.Helper()
	goBin, err := exec.LookPath("go")
	if err != nil {
		t.Fatalf("locate go: %v", err)
	}
	out, err := exec.Command(goBin, "env", "GOROOT").Output()
	if err != nil {
		var exit *exec.ExitError
		if errors.As(err, &exit) {
			t.Fatalf("go env GOROOT: %v\n%s", err, exit.Stderr)
		}
		t.Fatalf("go env GOROOT: %v", err)
	}
	dir := strings.TrimSpace(string(out))
	info, statErr := os.Stat(filepath.Join(dir, "src"))
	if !filepath.IsAbs(dir) || statErr != nil || !info.IsDir() {
		t.Fatalf("go env GOROOT returned %q: %v", dir, statErr)
	}
	return dir
}
