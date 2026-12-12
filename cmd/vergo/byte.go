package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/transition"
)

// Byte contracts describe a returned value. Exhaustion (none) can never
// satisfy the existential, even when the caller writes a trivial postcondition.
func byteSpec(c check.Contract) string {
	var bind, pre, call strings.Builder
	for i := range c.Inputs {
		fmt.Fprintf(&bind, "∀ x%d : Nat, ", i)
		fmt.Fprintf(&pre, "x%d < 256 → ", i)
		fmt.Fprintf(&call, " x%d", i)
	}
	return fmt.Sprintf(`
def prefixSum : Nat → Nat
  | 0 => 0
  | i+1 => prefixSum i + i

def ByteContract : Prop :=
  %s%s∃ out, implementation%s = some out ∧ (%s)
`, bind.String(), pre.String(), call.String(), c.Post)
}

func byteLoop(action, dir, pkg, fn, contract, proof string, w io.Writer, r map[string]any, targets []string) (string, error) {
	p, err := transition.Load(dir, pkg, fn)
	if err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	if err = transition.Validate(p); err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	if action == "extract" {
		return "", json.NewEncoder(w).Encode(p)
	}
	if (action == "check" || action == "validate") && (len(targets) != 1 || targets[0] != p.Package) {
		return "", errors.New("source manifest and frontend package disagree")
	}
	model, err := transition.Render(p)
	if err != nil {
		return "", err
	}
	cert, err := transition.Certificate(p)
	if err != nil {
		return "", err
	}
	source := model + "\n" + cert + "\n"
	if action == "validate" {
		source += "\ntheorem checked : StepAgreement := step_validated\n#print axioms checked\n"
	}
	if contract != "" {
		data, err := os.ReadFile(contract)
		if err != nil {
			return "", err
		}
		c, err := check.DecodeSignature(data, p.Inputs, p.Result)
		if err != nil {
			return "", err
		}
		r["contract_sha256"] = digest(data)
		source += byteSpec(c)
		if proof != "" {
			body, err := os.ReadFile(proof)
			if err != nil {
				return "", err
			}
			tactics, err := check.Tactics(string(body))
			if err != nil {
				return "", err
			}
			r["proof_sha256"] = digest(body)
			source += "\ntheorem checked : StepAgreement ∧ ByteContract := by\n  refine ⟨step_validated, ?_⟩\n  unfold ByteContract\n  " + tactics + "\n#print axioms checked\n"
		}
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
	r["ir_version"] = p.Version
	r["ir_sha256"] = digest(raw)
	r["model_sha256"] = digest([]byte(model))
	r["certificate_sha256"] = digest([]byte(cert))
	return source, nil
}
