package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func TestEqualPacket(t *testing.T) {
	args := []string{"-profile", "scan", "-pkg", "slices", "-func", "Equal", "-spec", "equal"}
	type packet struct {
		Status  string
		Modules map[string]string
		Hashes  map[string]string  `json:"module_sha256"`
		Sites   []core.Obligation  `json:"obligations"`
		Diags   []check.Diagnostic `json:"lean_diagnostics"`
	}
	runPacket := func(action string, extra ...string) packet {
		t.Helper()
		var b bytes.Buffer
		err := run(append(append([]string{action}, args...), extra...), &b)
		var p packet
		if e := json.Unmarshal(b.Bytes(), &p); e != nil || (err == nil) != (action == "obligations") {
			t.Fatalf("unexpected %s %v %v", action, err, e)
		}
		return p
	}
	p := runPacket("obligations")
	if len(p.Sites) == 0 || p.Status != "obligations_generated" || len(p.Modules) != 4 {
		t.Fatal("incomplete obligations")
	}
	for _, name := range []string{"Model", "Contract", "Target", "Audit"} {
		if p.Modules[name] == "" || digest([]byte(p.Modules[name])) != p.Hashes[name] {
			t.Fatal(name)
		}
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	proof := filepath.Join(t.TempDir(), "Partial.lean")
	if err := os.WriteFile(proof, []byte("import Contract\ntheorem proved : Contract := by\n  intro xs ys hx hy\n"), 0600); err != nil {
		t.Fatal(err)
	}
	q := runPacket("check", "-proof", proof)
	if q.Status != "unknown" || !reflect.DeepEqual(p.Sites, q.Sites) || len(q.Diags) == 0 || q.Diags[0].Module != "Proof" || len(q.Diags[0].Goals) == 0 || len(q.Diags[0].Goals[0].Hypotheses) == 0 {
		t.Fatalf("missing Lean goals %+v", q.Diags)
	}
	for name, h := range p.Hashes {
		if q.Hashes[name] != h {
			t.Fatalf("changed %s", name)
		}
	}
	if err := run(append(append([]string{"obligations"}, args...), "-proof", proof), &bytes.Buffer{}); err == nil {
		t.Fatal("accepted proof during freeze")
	}
}
