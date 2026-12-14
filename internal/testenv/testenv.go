// Package testenv locates the tools and trees the tests actually run.
package testenv

import (
	"os/exec"
	"strings"
	"testing"
)

// GOROOT returns the standard-library tree of the go command on PATH.
// Native-replay overlays and direct reads of installed Go sources must use
// that tree: go run, go list, and the compiler resolve it with `go env GOROOT`.
func GOROOT(t testing.TB) string {
	t.Helper()
	out, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatalf("go env GOROOT: %v", err)
	}
	dir := strings.TrimSpace(string(out))
	if dir == "" {
		t.Fatal("go env GOROOT returned an empty path")
	}
	return dir
}
