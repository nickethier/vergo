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
	// The examples have copies, as a user's module would.
	for _, example := range []struct{ dir, name string }{
		{"examples/distributed/counter", "network"},
		{"examples/distributed/payment", "stream"},
		{"examples/distributed/grpc", "stream"},
		{"examples/distributed/specs", "network"},
		{"examples/distributed/specs", "fencing"},
		{"examples/distributed/specs", "response"},
	} {
		dir, name := example.dir, example.name
		b, _ := specs.Find(name)
		copied, err := os.ReadFile("../" + dir + "/" + b.File())
		if err != nil {
			t.Fatal(err)
		}
		if _, rest, _ := bytes.Cut(copied, []byte("\n")); !bytes.Equal(rest, b.Source()) {
			t.Errorf("%s in %s is out of date. Delete it and run vergo model add %s -dir %s", b.File(), dir, name, dir)
		}
	}
}
