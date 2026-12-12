package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/loop"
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
	if action == "check" && (len(targets) != 1 || targets[0] != p.Package) {
		return "", errors.New("source manifest and frontend package disagree")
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
	source := model + spec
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
		source += "\ntheorem checked : LowerBoundSpec := by\n  " + tactics + "\n#print axioms checked\n"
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
	r["contract_sha256"] = digest([]byte(spec))
	r["model_sha256"] = digest([]byte(model))
	return source, nil
}
