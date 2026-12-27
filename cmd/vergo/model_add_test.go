package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/specs"
)

func TestModelAdd(t *testing.T) {
	dir := t.TempDir()
	add := func(args ...string) (string, error) {
		var out bytes.Buffer
		err := runModel(append([]string{"add"}, args...), &out)
		return out.String(), err
	}

	out, err := add()
	if err != nil {
		t.Fatal(err)
	}
	for _, b := range specs.Blocks {
		if !strings.Contains(out, b.Name+" ") || !strings.Contains(out, b.About) {
			t.Errorf("the list lacks %s:\n%s", b.Name, out)
		}
	}

	file := filepath.Join(dir, "network.qnt")
	out, err = add("network", "-dir", dir)
	if err != nil || !strings.Contains(out, "Created "+file) || !strings.Contains(out, `import network as net from "./network"`) || !strings.Contains(out, "pkg/simnet") {
		t.Fatalf("%v\n%s", err, out)
	}
	network, _ := specs.Find("network")
	data, err := os.ReadFile(file)
	if err != nil || !bytes.HasPrefix(data, []byte("// Copied from Vergo")) || !bytes.HasSuffix(data, network.Source()) {
		t.Fatalf("%v\n%s", err, data)
	}

	out, err = add("-dir", dir, "network", "recovery.qnt")
	if err != nil || !strings.Contains(out, "You already have "+file) || !strings.Contains(out, "Created "+filepath.Join(dir, "recovery.qnt")) {
		t.Fatalf("%v\n%s", err, out)
	}

	// An edited copy belongs to the user.
	if err := os.WriteFile(file, append(data, "// mine\n"...), 0o600); err != nil {
		t.Fatal(err)
	}
	if out, err = add("fencing", "network", "-dir", dir); err == nil || !strings.Contains(err.Error(), "is different") {
		t.Fatalf("%v\n%s", err, out)
	}
	if _, err := os.Stat(filepath.Join(dir, "fencing.qnt")); !os.IsNotExist(err) {
		t.Errorf("a refused command wrote a file: %v", err)
	}
	if _, err := add("netwrk"); err == nil || !strings.Contains(err.Error(), "no part named netwrk") || !strings.Contains(err.Error(), "network ") {
		t.Error(err)
	}
	if _, err := add("network", "-dir", filepath.Join(dir, "none")); err == nil || !strings.Contains(err.Error(), "not a directory") {
		t.Error(err)
	}
}

func TestModelImports(t *testing.T) {
	outer := t.TempDir()
	root := filepath.Join(outer, "module")
	if err := os.MkdirAll(filepath.Join(root, "orders"), 0o700); err != nil {
		t.Fatal(err)
	}
	for _, name := range []string{"network.qnt", "other.qnt"} {
		if err := os.WriteFile(filepath.Join(outer, name), []byte("module "+strings.TrimSuffix(name, ".qnt")+" {}\n"), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	for _, tc := range []struct{ from, want string }{
		{"../../network", "outside the Go module. Run vergo model add network -dir orders, and use import network as net from \"./network\""},
		{"../../other", "outside the Go module. Copy that file into your module"},
		{"./recovery", "imports orders/recovery.qnt, but there is no such file. Run vergo model add recovery -dir orders"},
		{"./gone", "imports orders/gone.qnt, but there is no such file"},
	} {
		model := "module orders {\n  import x.* from \"" + tc.from + "\"\n}\n"
		if err := os.WriteFile(filepath.Join(root, "orders", "orders.qnt"), []byte(model), 0o600); err != nil {
			t.Fatal(err)
		}
		if _, err := checkImports(root, "orders/orders.qnt"); err == nil || !strings.Contains(err.Error(), tc.want) {
			t.Errorf("%s: %v", tc.from, err)
		}
	}
}
