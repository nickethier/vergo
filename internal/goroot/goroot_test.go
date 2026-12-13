package goroot_test

import (
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/goroot"
)

func TestDirMatchesGoEnv(t *testing.T) {
	goBin, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	out, err := exec.Command(goBin, "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	want := strings.TrimSpace(string(out))
	if got := goroot.Dir(t); got != want {
		t.Fatalf("Dir() = %q, go env GOROOT = %q", got, want)
	}
}
