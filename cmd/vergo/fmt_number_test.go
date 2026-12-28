package main

import (
	"os/exec"
	"testing"
)

// The target fmt-number is about a part of fmt/format.go with a few edits. The
// tests in its directory require it to be exactly the edited source of this Go
// release, and compare it with fmt.Sprintf.
func TestFmtNumberSource(t *testing.T) {
	cmd := exec.Command("go", "test", "-count=1", "./fmt/number")
	cmd.Dir = "../../stdlib"
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
