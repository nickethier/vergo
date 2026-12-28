package main

import (
	"os"
	"os/exec"
	"runtime"
	"testing"
)

// The proofs about io.ReadAll are about a copy of Go's source with a few changes.
// The tests next to the copy make it again from the selected Go release, and
// compare what it returns with Go.
func TestReadAllSource(t *testing.T) {
	arches := []string{runtime.GOARCH}
	if runtime.GOOS == "linux" && runtime.GOARCH == "amd64" {
		arches = append(arches, "386")
	}
	for _, arch := range arches {
		cmd := exec.Command("go", "test", "-count=1", "./io/readall")
		cmd.Dir = "../../stdlib"
		cmd.Env = append(os.Environ(), "GOARCH="+arch)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Errorf("%s: %v\n%s", arch, err, out)
		}
	}
}
