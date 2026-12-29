package main

import (
	"os"
	"os/exec"
	"runtime"
	"testing"
)

// The target sha256-sums is about Go's SHA-256 with a few edits. The tests in its
// directory require it to be exactly the edited source of this Go release, and
// compare it with crypto/sha256.
func TestSHA256Source(t *testing.T) {
	arches := []string{runtime.GOARCH}
	if runtime.GOOS == "linux" && runtime.GOARCH == "amd64" {
		arches = append(arches, "386")
	}
	for _, arch := range arches {
		cmd := exec.Command("go", "test", "-count=1", "./crypto/sha256")
		cmd.Dir = "../../stdlib"
		cmd.Env = append(os.Environ(), "GOARCH="+arch)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Errorf("%s: %v\n%s", arch, err, out)
		}
	}
}
