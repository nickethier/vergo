package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/loop"
	"github.com/nickethier/vergo/internal/transition"
)

// The contract is bound to the generated implementation before proof declarations.
// Naturals strictly generalize uint64 elements because only comparison is allowed.
func lowerBoundSpec(bits int) string {
	return fmt.Sprintf(`
def LowerBoundSpec : Prop :=
  ∀ (xs : List Nat) (key : Nat), xs.length < %d → xs.Pairwise (· ≤ ·) →
    ∃ i, implementation xs key = some i ∧ i ≤ xs.length ∧
      (∀ j : Fin xs.length, j.val < i → xs[j.val] < key) ∧
      (∀ j : Fin xs.length, i ≤ j.val → key ≤ xs[j.val])
`, uint64(1)<<(bits-1))
}

func search(action, dir, pkg, fn, proof, helper string, w io.Writer, r map[string]any, targets []string) (string, error) {
	p, err := loop.Load(dir, pkg, fn)
	if err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	typed, err := loop.Typed(p)
	if err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	transitionJSON, err := json.Marshal(typed)
	if err != nil {
		return "", err
	}
	r["transition_sha256"] = digest(transitionJSON)
	if action == "extract" {
		return "", json.NewEncoder(w).Encode(p)
	}
	if (action == "check" || action == "validate") && (len(targets) != 1 || targets[0] != p.Package) {
		return "", errors.New("source manifest and frontend package disagree")
	}
	if p.Helper != nil && action == "validate" {
		r["status"] = "unsupported"
		return "", errors.New("slice validation requires an inline loop")
	}
	if p.Helper == nil && helper != "" {
		return "", errors.New("unused helper proof")
	}
	var model string
	if p.Helper != nil && helper != "" {
		body, e := os.ReadFile(helper)
		if e != nil {
			return "", e
		}
		tactics, e := check.Tactics(string(body))
		if e != nil {
			return "", e
		}
		r["helper_proof_sha256"] = digest(body)
		r["helper"] = p.Helper.Name
		model, err = loop.RenderWithHelper(p, tactics)
	} else {
		if p.Helper != nil && (action == "check" || proof != "") {
			return "", errors.New("unresolved midpoint call: supply -helper-proof")
		}
		model, err = loop.Render(p)
	}
	if err != nil {
		return "", err
	}
	spec := lowerBoundSpec(p.Bits)
	goal := "LowerBoundSpec"
	source := model
	prefix := ""
	if p.Helper == nil {
		cert, e := transition.SliceCertificate(typed)
		if e != nil {
			return "", e
		}
		agreement, lemma := "SliceAgreement", "slice_validated"
		r["certificate_sha256"] = digest([]byte(cert))
		source += cert
		goal = agreement + " ∧ " + goal
		prefix = "refine ⟨" + lemma + ", ?_⟩\n  "
		if action == "validate" {
			source += "\ntheorem checked : " + agreement + " := " + lemma + "\n#print axioms checked\n"
		}
	}
	if action != "validate" {
		source += spec
	}
	if proof != "" {
		body, e := os.ReadFile(proof)
		if e != nil {
			return "", e
		}
		r["proof_sha256"] = digest(body)
		tactics, e := check.Tactics(string(body))
		if e != nil {
			return "", e
		}
		source += "\ntheorem checked : " + goal + " := by\n  " + prefix + tactics + "\n#print axioms checked\n"
	}
	if action == "emit" {
		_, err = io.WriteString(w, source)
		return "", err
	}
	raw, err := json.Marshal(p)
	if err != nil {
		return "", err
	}
	r["package"] = p.Package
	r["int_bits"] = p.Bits
	r["ir_version"] = p.Version
	r["ir_sha256"] = digest(raw)
	if action != "validate" {
		r["contract_sha256"] = digest([]byte(spec))
	}
	r["model_sha256"] = digest([]byte(model))
	return source, nil
}
