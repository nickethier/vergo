package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestCLIProofModule(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	path := filepath.Join(t.TempDir(), "Quot.lean")
	const proof = `import Contract

-- A comment can discuss sorry and commands like #check.
private theorem quotient_spec : Contract := by
  intro x y _ _
  by_cases h : y = 0 <;> simp [implementation, h]

theorem proved : Contract := quotient_spec
`
	args := []string{"check", "-pkg", dir, "-func", "Quot", "-contract", dir + "/Quot.lean", "-proof", path}
	for _, src := range []string{proof, "import Contract\ntheorem proved : True := True.intro\n"} {
		if err := os.WriteFile(path, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
		var b bytes.Buffer
		err := run(args, &b)
		var result struct {
			Status, Diagnostics string
			Modules             map[string]string `json:"module_sha256"`
			Proof               string            `json:"proof_sha256"`
		}
		if e := json.Unmarshal(b.Bytes(), &result); e != nil {
			t.Fatal(e)
		}
		if result.Proof != digest([]byte(src)) || result.Modules["Proof"] != digest([]byte(proofSource(src, ""))) || len(result.Modules["Target"]) != 64 || len(result.Modules["Audit"]) != 64 {
			t.Fatalf("missing proof or audit evidence: %+v", result)
		}
		if src == proof {
			if err != nil || result.Status != "model_proved" {
				t.Fatalf("%v: %s", err, result.Diagnostics)
			}
		} else if err == nil || result.Status != "unknown" || !strings.Contains(result.Diagnostics, "Audit.lean") {
			t.Fatalf("expected rejection in Audit: %v %+v", err, result)
		}
	}
}
