package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
)

func TestTracePacket(t *testing.T) {
	args := []string{"-profile", "auto", "-pkg", "../../examples/records", "-func", "State.Step", "-contract", "../../examples/records/Step.lean"}
	var buf bytes.Buffer
	if err := run(append([]string{"obligations"}, args...), &buf); err != nil {
		t.Fatal(err)
	}
	var packet struct {
		Modules map[string]string
		Hashes  map[string]string `json:"module_sha256"`
	}
	if err := json.Unmarshal(buf.Bytes(), &packet); err != nil {
		t.Fatal(err)
	}
	lib, ok := contracts.Support("Trace")
	if !ok || packet.Modules["Trace"] != lib || packet.Hashes["Trace"] != digest([]byte(lib)) {
		t.Fatal("missing or unbound trace module")
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	// The flattened export must run without Vergo's temporary import path.
	buf.Reset()
	if err := run(append([]string{"emit"}, append(args, "-proof", "../../examples/records/StepProof.lean")...), &buf); err != nil {
		t.Fatal(err)
	}
	const probes = `
example (events : List Nat) : 5 ≤ Vergo.Trace.run Nat.add 5 events :=
  Vergo.Trace.invariant (I := fun n => 5 ≤ n) (by decide) (fun x e h => Nat.le_trans h (Nat.le_add_right x e)) events

example : Vergo.Trace.run (fun n x : Nat => 10*n+x) 0 ([1,2] ++ [3]) = 123 := by
  rw [Vergo.Trace.run_append]
  decide

-- Accept at the limit, reject an unaffordable request, then accept zero.
-- The first acceptance wraps the counter and the second increments it.
example : Vergo.Trace.run Contract.step ⟨5, -1, false⟩
    [(⟨5,true⟩,5), (⟨1,true⟩,1), (⟨0,true⟩,0)] = ⟨0,1,false⟩ := by decide
`
	if _, out, err := check.Run(buf.String() + probes); err != nil {
		t.Fatalf("%v: %.1000s", err, out)
	}
}

func TestTraceRejectsBadLedger(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	const root = "../../examples/records/"
	src, err := os.ReadFile(root + "Step.lean")
	if err != nil {
		t.Fatal(err)
	}
	// Only change the ledger. OneStep and the extracted model are untouched.
	changed := strings.Replace(string(src), "l.accepted + 1", "l.accepted + 2", 1)
	path := filepath.Join(t.TempDir(), "Bad.lean")
	if err := os.WriteFile(path, []byte(changed), 0600); err != nil {
		t.Fatal(err)
	}
	bad := replayCheck(t, "unknown", "-profile", "auto", "-pkg", root, "-func", "State.Step", "-contract", path, "-proof", root+"StepProof.lean")
	if !strings.Contains(bad.Diagnostics, "Proof.lean:") {
		t.Fatalf("expected failed preservation proof: %.500s", bad.Diagnostics)
	}
}
