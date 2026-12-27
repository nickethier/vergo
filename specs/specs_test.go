package specs_test

import (
	"bytes"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/specs"
)

func TestBlocks(t *testing.T) {
	for _, b := range specs.Blocks {
		if !strings.Contains(string(b.Source()), "\nmodule "+b.Name+" {\n") {
			t.Errorf("%s does not define module %s", b.File(), b.Name)
		}
	}
	// The example has a copy, as a user's module would.
	const file = "../examples/distributed/counter/network.qnt"
	copied, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	network, _ := specs.Find("network")
	if _, rest, _ := bytes.Cut(copied, []byte("\n")); !bytes.Equal(rest, network.Source()) {
		t.Errorf("%s is out of date. Delete it and run vergo model add network -dir examples/distributed/counter", file)
	}
}
