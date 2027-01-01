package main

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/testutil"
)

func TestScalarPolicies(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	t.Chdir(dir)
	write := func(name, s string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/probe"))
	write("a.go", "package probe\nfunc Add(x,y uint8)uint8{return x+y}")
	write("a_test.go", `package probe
func RuleInverse(x,y uint8)bool{return Add(x,y)-y==x}
func RuleBad(x,y uint8)bool{return x<=Add(x,y)}
func RuleBlocked(x []int)bool{return len(x)>=0}
`)
	call := func(success bool, args ...string) string {
		t.Helper()
		var out bytes.Buffer
		err := run(append([]string{"prove", "--json"}, args...), &out)
		if (err == nil) != success {
			t.Fatalf("%v: %v, %s", args, err, &out)
		}
		return out.String()
	}
	call(false)
	call(false, "-policy", "auto")
	call(false, "-policy", "native", "-timeout", "0s")
	call(false, "-policy", "native", "-run", "RuleBlocked")
	call(false, "-policy", "native", "-timeout", "1ns", "-run", "RuleInverse")
	receipt := filepath.Join(t.TempDir(), "receipt.json")
	good := []string{"-policy", "native", "-run", "^RuleInverse$", "-cache", t.TempDir()}
	call(true, append(good, "-receipt", receipt)...)
	if s := call(true, append(good, "-compare", receipt)...); !strings.Contains(s, `"Reused":1`) {
		t.Fatal(s)
	}
	b, err := os.ReadFile(receipt)
	if err != nil {
		t.Fatal(err)
	}
	t.Run("target drift", func(t *testing.T) {
		arch := "386"
		if runtime.GOARCH == arch {
			arch = "amd64"
		}
		t.Setenv("GOARCH", arch)
		call(false, append(good, "-compare", receipt)...)
	})
	write(receipt, string(b)+"{}")
	call(false, append(good, "-compare", receipt)...)
	write(receipt, string(b))
	write("a.go", "package probe\nfunc Add(x,y uint8)uint8{return x+y} // changed")
	call(false, append(good, "-compare", receipt)...)
	if s := call(false, "-policy", "native", "-run", "RuleBad", "-confirm-go"); !strings.Contains(s, "confirmed in Go: example.org/probe.RuleBad(255, 1)") {
		t.Fatal(s)
	}
	if _, err := exec.LookPath(lean.Command()); err != nil {
		return
	}
	for _, policy := range []string{"lean", "both", "replay"} {
		s := call(true, "-policy", policy, "-run", "RuleInverse")
		if !strings.Contains(s, `"Policy":"`+policy+`"`) || !strings.Contains(s, "axioms") {
			t.Fatal(s)
		}
	}
}
