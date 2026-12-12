package contracts

import (
	"bytes"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestPdqSortLemmas(t *testing.T) {
	src, err := os.ReadFile("PdqSortLemmas.lean")
	if err != nil {
		t.Fatal(err)
	}

	lean, err := exec.LookPath("lean")
	if err != nil {
		t.Skip("Lean not installed; run scripts/verify.sh to require Lean")
	}
	version, err := exec.Command(lean, "--version").CombinedOutput()
	if err != nil || !bytes.Contains(version, []byte("version 4.22.0,")) {
		t.Fatalf("expected Lean 4.22.0: %v\n%s", err, version)
	}

	// Enumerate public theorems from Lean's environment so new declarations
	// are audited even if they use attributes or different formatting.
	const audit = `
open Lean Elab Command in
run_cmd do
  for (name, info) in (← getEnv).constants.toList do
    if (` + "`M4.PdqSort" + `).isPrefixOf name then
      if let .thmInfo _ := info then
        elabCommand (← ` + "`(#print axioms $(mkIdent name))" + `)
`
	path := filepath.Join(t.TempDir(), "PdqSortAudit.lean")
	if err := os.WriteFile(path, bytes.Join([][]byte{[]byte("import Lean\n"), src, []byte(audit)}, nil), 0600); err != nil {
		t.Fatal(err)
	}
	// Compile the original independently so the audit import cannot mask an
	// accidental dependency of the helper library.
	if out, err := exec.Command(lean, "-DwarningAsError=true", "PdqSortLemmas.lean").CombinedOutput(); err != nil {
		t.Fatalf("compile PdqSortLemmas.lean: %v\n%s", err, out)
	}
	out, err := exec.Command(lean, "-DwarningAsError=true", path).CombinedOutput()
	if err != nil {
		t.Fatalf("audit PdqSortLemmas.lean: %v\n%s", err, out)
	}
	lineRE := regexp.MustCompile(`^'M4\.PdqSort\.[^']+' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])$`)
	lines := strings.Split(strings.TrimSpace(string(out)), "\n")
	for _, line := range lines {
		match := lineRE.FindStringSubmatch(line)
		if match == nil {
			t.Fatalf("unexpected axiom audit output: %q", line)
		}
		if match[1] == "" {
			continue
		}
		for _, axiom := range strings.Split(match[1], ", ") {
			switch axiom {
			case "propext", "Classical.choice", "Quot.sound":
			default:
				t.Errorf("unexpected axiom: %s", line)
			}
		}
	}
	t.Logf("audited %d theorem declarations, including generated proofs", len(lines))
}
