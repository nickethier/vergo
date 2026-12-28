package main

import (
	"os/exec"
	"testing"
)

// The target netip-parse-addr is about an edited copy of Go's source. The tests
// of that copy are in the module stdlib, which a run of the tests here leaves
// out. They require the copy to be exactly the edited source of this Go release,
// and compare it with netip.ParseAddr.
func TestNetipParseSource(t *testing.T) {
	cmd := exec.Command("go", "test", "-count=1", "./net/netip/parse")
	cmd.Dir = "../../stdlib"
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
