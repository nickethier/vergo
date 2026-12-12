package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/scan"
)

// Contracts are selected independently of the function's name and body.
// A mismatched signature would leave some arguments unquantified.
func contractFor(p *scan.Program, kind string) (string, error) {
	inputs := []string{"[]uint64"}
	result := "bool"
	switch kind {
	case "equal":
		inputs = append(inputs, "[]uint64")
	case "index", "contains":
		inputs = append(inputs, "uint64")
		if kind == "index" {
			result = "int"
		}
	case "min", "max":
		result = "uint64"
	default:
		return "", fmt.Errorf("unknown scan specification %q", kind)
	}
	spec := scan.Spec(kind, p.Bits)
	if spec == "" || !slices.Equal(inputs, p.Inputs) || result != p.Result {
		return "", fmt.Errorf("%s requires (%s) %s", kind, strings.Join(inputs, ", "), result)
	}
	return spec, nil
}

func contractProof(path, field string, r map[string]any) (string, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	tactics, err := check.Tactics(string(data))
	if err != nil {
		return "", err
	}
	r[field] = digest(data)
	return "\ntheorem proved : Contract := by\n  unfold Contract\n  " + tactics + "\n", nil
}

func scanLoop(action, dir, pkg, fn, kind, proof, helper string, w io.Writer, r map[string]any, targets []string) (string, error) {
	p, err := scan.Load(dir, pkg, fn)
	if err != nil {
		r["status"] = "unsupported"
		return "", err
	}
	if (action == "validate" || action == "check") && (len(targets) != 1 || targets[0] != p.Package) {
		return "", errors.New("source manifest and frontend package disagree")
	}
	if action == "extract" {
		return "", json.NewEncoder(w).Encode(p)
	}
	if p.Callee == nil && helper != "" {
		return "", errors.New("unused helper proof")
	}
	if p.Callee != nil && proof != "" && helper == "" {
		return "", errors.New("supply -helper-proof for the called index function")
	}
	raw, err := json.Marshal(p)
	if err != nil {
		return "", err
	}
	r["ir_version"], r["ir_sha256"], r["transition_sha256"] = 1, digest(raw), digest(raw)
	r["package"], r["int_bits"] = p.Package, p.Bits
	r["specialization"] = "(" + strings.Join(p.Inputs, ", ") + ") " + p.Result
	model, cert, err := scan.Render(p)
	if err != nil {
		return "", err
	}
	r["model_sha256"], r["certificate_sha256"] = digest([]byte(model)), digest([]byte(cert))
	source := "import Std\n"
	goals, terms := "ScanAgreement", "scan_validated"
	if q := p.Callee; q != nil {
		child, agreement, e := scan.Render(q)
		if e != nil {
			return "", e
		}
		encoded, e := json.Marshal(q)
		if e != nil {
			return "", e
		}
		r["helper"], r["helper_ir_sha256"] = q.Function, digest(encoded)
		r["helper_model_sha256"], r["helper_certificate_sha256"] = digest([]byte(child)), digest([]byte(agreement))
		source += "namespace Child\n" + strings.TrimPrefix(child, "import Std") + "\n" + agreement + "\n"
		goals += ", Child.ScanAgreement"
		terms += ", Child.scan_validated"
		if kind != "" {
			spec, e := contractFor(q, "index")
			if e != nil {
				return "", e
			}
			r["helper_contract_sha256"] = digest([]byte(spec))
			source += spec
			if helper != "" {
				thm, e := contractProof(helper, "helper_proof_sha256", r)
				if e != nil {
					return "", e
				}
				source += thm
				goals += ", Child.Contract"
				terms += ", Child.proved"
			}
		}
		source += "\nend Child\n"
	}
	source += strings.TrimPrefix(model, "import Std") + "\n" + cert + "\n"
	if kind != "" {
		spec, e := contractFor(p, kind)
		if e != nil {
			return "", e
		}
		r["contract_sha256"], r["spec"] = digest([]byte(spec)), kind
		source += spec
		if proof != "" {
			thm, e := contractProof(proof, "proof_sha256", r)
			if e != nil {
				return "", e
			}
			source += thm
			goals += ", Contract"
			terms += ", proved"
		}
	}
	if action == "validate" || proof != "" {
		if strings.Contains(terms, ",") {
			terms = "⟨" + terms + "⟩"
		}
		source += "\ntheorem checked : " + strings.ReplaceAll(goals, ", ", " ∧ ") + " := " + terms + "\n#print axioms checked\n"
	}
	if action == "emit" {
		_, err = io.WriteString(w, source)
		return "", err
	}
	return source, nil
}
