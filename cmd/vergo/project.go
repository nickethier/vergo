package main

import (
	"errors"
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
)

// project keeps the generated program, approved propositions, proof code and
// final verifier-owned statement in separate Lean environments. Empty proof
// input is useful for emit. Such a project has no Audit and cannot be checked.
func project(bits int, model, contract, proof, helperNS, helperContract, helperProof string, validate bool) ([]check.Module, error) {
	ms := []check.Module{{Name: "Model", Source: model}}
	if helperNS == "" && (helperContract != "" || helperProof != "") {
		return nil, errors.New("unexpected helper contract or proof")
	}
	if validate {
		if proof != "" || helperProof != "" {
			return nil, errors.New("validation uses no proof files")
		}
		return append(ms, auditModule(helperNS, false)), nil
	}
	if contract == "" {
		if proof != "" || helperProof != "" || helperContract != "" {
			return nil, errors.New("proof requires a contract")
		}
		return ms, nil
	}
	target, err := contracts.Target(bits)
	if err != nil {
		return nil, err
	}
	ms = append(ms, check.Module{Name: "Target", Source: target})
	header, body := splitImports(contract)
	ms = appendSupportModules(ms, header)
	contract = header + inNamespace("Contract", body)
	if helperNS != "" {
		if proof != "" && helperProof == "" {
			return nil, fmt.Errorf("supply -helper-proof for %s", helperNS)
		}
		if helperContract == "" && helperProof != "" {
			return nil, errors.New("helper proof requires a helper contract")
		}
		if helperContract != "" {
			helperHeader, helperBody := splitImports(helperContract)
			if helperHeader != header {
				contract = helperHeader + contract
			}
			contract += "\n" + inNamespace(helperNS+".Contract", helperBody)
		}
	}
	ms = append(ms, check.Module{Name: "Contract", Source: contract})
	if helperProof != "" {
		ms = append(ms, check.Module{Name: "HelperProof", Source: proofSource(helperProof, helperNS)})
	}
	if proof == "" {
		return ms, nil
	}
	src := proofSource(proof, "")
	if helperNS != "" {
		src = "import HelperProof\n" + src
	}
	ms = append(ms, check.Module{Name: "Proof", Source: src}, auditModule(helperNS, true))
	return ms, nil
}

// Emit imported support modules before their dependents for standalone export.
func appendSupportModules(ms []check.Module, header string) []check.Module {
	seen := make(map[string]bool)
	var visit func(string)
	visit = func(imports string) {
		for line := range strings.SplitSeq(imports, "\n") {
			fields := strings.Fields(line)
			if len(fields) != 2 || fields[0] != "import" || seen[fields[1]] {
				continue
			}
			name := fields[1]
			seen[name] = true
			if src, found := contracts.Support(name); found {
				deps, _ := splitImports(src)
				visit(deps)
				ms = append(ms, check.Module{Name: name, Source: src})
			}
		}
	}
	visit(header)
	return ms
}

func inNamespace(ns, body string) string {
	return "namespace " + ns + "\n" + body + "\nend " + ns + "\n"
}

// A full proof module can declare ordinary Lean lemmas and use comments.
// The short form is a tactic body for the existing .proof files. Lean checks
// both forms against the same statement in a fresh downstream module.
func proofSource(src, ns string) string {
	header, body := splitImports(src)
	if header == "" {
		header = "import Contract\n"
		body = "theorem proved : Contract := by\n  unfold Contract\n  " +
			strings.ReplaceAll(strings.TrimSpace(src), "\n", "\n  ") + "\n"
	}
	if ns == "" {
		return header + inNamespace("Proof", "open Contract\n"+body)
	}
	// Keep short references such as Callee0.proved usable in caller
	// proofs. The audit always uses the fully qualified declaration.
	nested := inNamespace("Proof", "open "+ns+".Contract\n"+body)
	return header + inNamespace(ns, nested+"export Proof (proved)\n")
}

func auditModule(ns string, withProof bool) check.Module {
	header := "import Model\n"
	goals, terms := []string{"Agreement"}, []string{"validated"}
	if withProof {
		header += "import Contract\nimport Proof\n"
		goals = append(goals, "Contract.Contract")
		terms = append(terms, "Proof.proved")
	}
	if ns != "" {
		goals = append(goals, ns+".Agreement")
		terms = append(terms, ns+".validated")
		if withProof {
			goals = append(goals, ns+".Contract.Contract")
			terms = append(terms, ns+".Proof.proved")
		}
	}
	rhs := strings.Join(terms, ", ")
	if len(terms) > 1 {
		rhs = "⟨" + rhs + "⟩"
	}
	return check.Module{
		Name: "Audit",
		Source: header + "\ntheorem checked : " + strings.Join(goals, " ∧ ") +
			" := " + rhs + "\n#print axioms checked\n",
	}
}

// splitImports moves only leading import lines. Keep ordinary source comments
// and declarations in the body. A tactic fragment has no import header.
func splitImports(src string) (string, string) {
	var header, body strings.Builder
	for src != "" {
		s := strings.TrimLeft(src, " \t\r\n")
		body.WriteString(src[:len(src)-len(s)])
		if strings.HasPrefix(s, "/-") {
			// Lean block comments may nest. Skip them intact, including any
			// sample import lines inside a documentation comment.
			i, depth := 2, 1
			for i < len(s) && depth > 0 {
				switch {
				case strings.HasPrefix(s[i:], "/-"):
					depth++
					i += 2
				case strings.HasPrefix(s[i:], "-/"):
					depth--
					i += 2
				default:
					i++
				}
			}
			body.WriteString(s[:i])
			src = s[i:]
			continue
		}
		line, rest, _ := strings.Cut(s, "\n")
		switch {
		case strings.HasPrefix(s, "--"):
			body.WriteString(line + "\n")
		case strings.HasPrefix(s, "import ") || strings.HasPrefix(s, "import\t"):
			header.WriteString(line + "\n")
		default:
			return header.String(), body.String() + s
		}
		src = rest
	}
	return header.String(), body.String()
}

// flatten is for standalone source export only. RunModules always checks the
// original project, retaining module boundaries and its separate audit.
func flatten(ms []check.Module) string {
	local := map[string]bool{}
	for _, m := range ms {
		local[m.Name] = true
	}
	var imports, code strings.Builder
	seen := map[string]bool{}
	for _, m := range ms {
		header, body := splitImports(m.Source)
		for line := range strings.SplitSeq(header, "\n") {
			fields := strings.Fields(line)
			if len(fields) < 2 || local[fields[1]] || seen[fields[1]] {
				continue
			}
			seen[fields[1]] = true
			imports.WriteString(line + "\n")
		}
		code.WriteString("\n" + body + "\n")
	}
	return imports.String() + code.String()
}
