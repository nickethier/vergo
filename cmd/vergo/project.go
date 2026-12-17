package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"reflect"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
	"github.com/nickethier/vergo/internal/core"
)

type renderedInterfaces struct {
	Functions []core.RenderInterface `json:"functions"`
	Dispatch  *core.RenderInterface  `json:"dispatch,omitempty"`
}

func renderInterfaces(roots []*core.Program, kind string, machine bool) (string, renderedInterfaces, error) {
	var model string
	var interfaces renderedInterfaces
	var err error
	if machine {
		var dispatch core.RenderInterface
		model, dispatch, interfaces.Functions, err = core.RenderMachineWithInterfaces(roots)
		interfaces.Dispatch = &dispatch
	} else {
		var root core.RenderInterface
		model, root, err = core.RenderWithInterface(roots[0], kind)
		interfaces.Functions = []core.RenderInterface{root}
	}
	if err != nil {
		return "", renderedInterfaces{}, err
	}
	if len(roots) != len(interfaces.Functions) {
		return "", renderedInterfaces{}, errors.New("rendering did not describe all selected targets")
	}
	for i, p := range roots {
		if err := validateRecordedReceiverDomain(p, interfaces.Functions[i]); err != nil {
			return "", renderedInterfaces{}, err
		}
	}
	return model, interfaces, nil
}

func validateRecordedReceiverDomain(p *core.Program, boundary core.RenderInterface) error {
	if (p.FailureState && p.Step == nil) != (boundary.Adapter == core.MemoryOutcomeAdapter) {
		return fmt.Errorf("%s: incorrect failure state convention", p.Function)
	}
	if p.HasUnwind() != (boundary.Adapter == core.UnwindAdapter) || p.MemoryWidth() != boundary.MemoryWidth() || p.HasMemoryTriple() != boundary.MemoryTriple || p.HasMemoryPair() != boundary.MemoryPair || p.WritableReceiver != boundary.WritableReceiver || p.ReadOnlyReceiver != boundary.ReadOnlyReceiver || len(p.RenderedCallees()) != len(boundary.Callees) {
		return fmt.Errorf("%s: rendering did not record the receiver domain", p.Function)
	}
	if p.HasUnwind() || p.WritableReceiver || p.MemoryWidth() > 0 {
		if len(boundary.Results) != len(p.Results) {
			return fmt.Errorf("%s: receiver result count differs from IR", p.Function)
		}
		for i, typ := range p.Results {
			if boundary.Results[i].GoType != typ {
				return fmt.Errorf("%s: receiver result %d differs from IR", p.Function, i+1)
			}
		}
	}
	for i, callee := range p.RenderedCallees() {
		if err := validateRecordedReceiverDomain(callee, boundary.Callees[i]); err != nil {
			return err
		}
	}
	return nil
}

// A receipt can be read without its source IR. Check the receiver shape
// before trusting the assumptions attached to the root functions.
func validReceiverTree(root core.RenderInterface) bool {
	if root.MemoryRoots < 0 || (root.MemoryRoots != 0 && (root.MemoryPair || root.MemoryTriple)) ||
		(root.MemoryPair && root.MemoryTriple) || !root.ValidFailureState() {
		return false
	}
	if root.MapOrder {
		last := len(root.Binders) - 1
		return root.MemoryWidth() == 0 && !root.ReadOnlyReceiver && !root.WritableReceiver &&
			!root.Writable && root.Adapter == "direct" && len(root.Callees) == 0 && len(root.Results) == 1 &&
			last >= 0 && !root.Binders[last].Padding && root.Binders[last].Value.GoType == "bool" && root.Binders[last].Value.LeanType == "Bool"
	}
	if root.Adapter == core.UnwindAdapter {
		if root.MemoryWidth() != 0 || root.ReadOnlyReceiver || root.Writable || root.WritableReceiver || len(root.Callees) != 0 || len(root.Binders) == 0 || root.Binders[0].Value.GoType != "uint64" || len(root.Results) != 4 || root.Results[0].GoType != "bool" {
			return false
		}
		for _, result := range root.Results[1:] {
			if !reflect.DeepEqual(root.Binders[0].Value, result) {
				return false
			}
		}
		for _, arg := range root.Binders {
			if arg.Padding || arg.Value.GoType != "bool" && arg.Value.GoType != "uint64" {
				return false
			}
		}
		return true
	}
	if (root.MemoryWidth() != 0 || root.Adapter == "fuel-step") && !root.ValidScalarHelpers() {
		return false
	}
	if width := root.MemoryWidth(); width != 0 {
		if root.Adapter != "direct" && root.Adapter != "panic-outcome" && root.Adapter != core.MemoryOutcomeAdapter && root.Adapter != "fuel-step" {
			return false
		}
		b, n := root.Binders, len(root.Results)
		if root.WritableReceiver || root.ReadOnlyReceiver || root.Writable || width > len(b)/2 || n < width {
			return false
		}
		if root.Adapter == "fuel-step" {
			if !root.MayExhaust || len(root.Slots) < width {
				return false
			}
			for _, slot := range root.Slots[len(root.Slots)-width:] {
				if !reflect.DeepEqual(slot, b[width].Value) {
					return false
				}
			}
		} else if root.MayExhaust || len(root.Slots) != 0 {
			return false
		}
		for i := 0; i < width; i++ {
			if b[i].Padding || b[i+width].Padding || b[i].Value.GoType != "uintptr" || b[i].Value.Width != root.Bits ||
				!strings.HasPrefix(b[i+width].Value.GoType, "record:") || !reflect.DeepEqual(b[i+width].Value, b[width].Value) ||
				!reflect.DeepEqual(b[i+width].Value, root.Results[n-width+i]) {
				return false
			}
		}
		return true
	}
	if root.WritableReceiver {
		// The final slot has the full receiver domain, including named
		// record identity and each field's target-dependent width.
		return !root.ReadOnlyReceiver && !root.Writable && len(root.Callees) == 0 &&
			len(root.Binders) > 0 && !root.Binders[0].Padding && len(root.Results) > 0 &&
			strings.HasPrefix(root.Binders[0].Value.GoType, "record:") &&
			reflect.DeepEqual(root.Binders[0].Value, root.Results[len(root.Results)-1])
	}
	for _, child := range root.Callees {
		if child.MapOrder || child.Adapter == core.UnwindAdapter || child.MemoryWidth() != 0 || child.WritableReceiver || child.ReadOnlyReceiver != root.ReadOnlyReceiver || !validReceiverTree(child) {
			return false
		}
	}
	return true
}

// renderingDigest binds the proof-facing plan and modeling assumptions to the
// translated IR and Model module without reassigning existing evidence hashes.
func renderingDigest(plan renderedInterfaces, assumptions map[string]string, ir, model string) (string, error) {
	var reads, writes, pairs, triples, roots, unwind, order bool
	for _, root := range plan.Functions {
		if !validReceiverTree(root) {
			return "", errors.New("inconsistent receiver domains in rendering evidence")
		}
		order = order || root.MapOrder
		triples = triples || root.MemoryTriple
		pairs = pairs || root.MemoryPair
		roots = roots || root.MemoryRoots > 0
		unwind = unwind || root.Adapter == core.UnwindAdapter
		reads = reads || root.ReadOnlyReceiver
		writes = writes || root.WritableReceiver
	}
	if d := plan.Dispatch; d != nil && (d.MapOrder || d.Adapter == core.UnwindAdapter || d.MemoryWidth() != 0 || d.ReadOnlyReceiver || d.WritableReceiver || !validReceiverTree(*d)) {
		return "", errors.New("invalid receiver domain on dispatch")
	}
	if rule, ok := assumptions[core.MapOrderKey]; ok != order || ok && rule != core.MapOrderAssumption {
		return "", errors.New("inconsistent map order domain")
	}
	if rule, ok := assumptions[core.UnwindKey]; ok != unwind || ok && rule != core.UnwindAssumption {
		return "", errors.New("inconsistent unwind domain")
	}
	if rule, ok := assumptions[core.MemoryRootsAssumptionKey]; ok != roots || ok && rule != core.MemoryRootsAssumption {
		return "", errors.New("inconsistent memory root domain")
	}
	if rule, ok := assumptions[core.MemoryTripleAssumptionKey]; ok != triples || ok && rule != core.MemoryTripleAssumption {
		return "", errors.New("inconsistent memory triple domain")
	}
	if rule, ok := assumptions[core.MemoryPairAssumptionKey]; ok != pairs || ok && rule != core.MemoryPairAssumption {
		return "", errors.New("rendering evidence lacks a matching memory pair domain")
	}
	rule, ok := assumptions[core.WritableReceiverAssumptionKey]
	if ok != writes || ok && rule != core.WritableReceiverAssumption {
		return "", errors.New("rendering evidence lacks a matching writable receiver domain")
	}
	receiverAssumption, recorded := assumptions[core.ReadOnlyReceiverAssumptionKey]
	if recorded != reads ||
		(recorded && receiverAssumption != core.ReadOnlyReceiverAssumption) {
		return "", errors.New("rendering evidence lacks a matching read-only receiver domain")
	}
	data, err := json.Marshal(struct {
		Interfaces  renderedInterfaces `json:"interfaces"`
		Assumptions map[string]string  `json:"model_assumptions,omitempty"`
		IR          string             `json:"ir_sha256"`
		Model       string             `json:"model_sha256"`
	}{plan, assumptions, ir, model})
	if err != nil {
		return "", err
	}
	return digest(data), nil
}

// project keeps the generated program, approved propositions, proof code and
// final verifier-owned statement in separate Lean environments. Empty proof
// input is useful for emit. Such a project has no Audit and cannot be checked.
type helperModule struct{ ns, contract, proof string }

// Helpers are in call order (parents precede dependencies). Their qualified
// model namespaces identify call paths, including repeated functions.
func project(bits int, model, contract, proof string, helpers []helperModule, validate bool, agreements ...string) ([]check.Module, error) {
	ms := []check.Module{{Name: "Model", Source: model}}
	var namespaces []string
	for _, h := range helpers {
		if h.ns == "" {
			return nil, errors.New("missing helper namespace")
		}
		namespaces = append(namespaces, h.ns)
		if validate && h.proof != "" {
			return nil, errors.New("validation uses no proof files")
		}
		if h.proof != "" && (contract == "" || h.contract == "") {
			return nil, errors.New("helper proof requires a contract")
		}
	}
	if validate {
		if proof != "" {
			return nil, errors.New("validation uses no proof files")
		}
		return append(ms, auditModule(false, namespaces, agreements...)), nil
	}
	if contract == "" {
		if proof != "" {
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
	body = inNamespace("Contract", body)
	for _, h := range helpers {
		if proof != "" && h.proof == "" {
			return nil, fmt.Errorf("supply -helper-proof for %s", h.ns)
		}
		if h.contract != "" {
			imports, decls := splitImports(h.contract)
			header += imports
			body += "\n" + inNamespace(h.ns+".Contract", decls)
		}
	}
	header = uniqueImports(header)
	ms = appendSupportModules(ms, header)
	ms = append(ms, check.Module{Name: "Contract", Source: header + body})
	var imports string
	for i := len(helpers) - 1; i >= 0; i-- {
		h := helpers[i]
		if h.proof == "" {
			continue
		}
		name := helperModuleName(i)
		var deps string
		for j := i + 1; j < len(helpers); j++ {
			if helpers[j].proof != "" && strings.HasPrefix(helpers[j].ns, h.ns+".") {
				deps += "import " + helperModuleName(j) + "\n"
			}
		}
		src := proofSource(h.proof, h.ns)
		if deps != "" {
			// A standalone helper proof may import HelperProof to name its
			// own callee. The enclosing graph assigns that callee a new index.
			header, body := splitImports(src)
			var imports strings.Builder
			for line := range strings.SplitSeq(header, "\n") {
				if strings.TrimSpace(line) != "import HelperProof" && line != "" {
					imports.WriteString(line + "\n")
				}
			}
			src = imports.String() + body
		}
		ms = append(ms, check.Module{Name: name, Source: deps + src})
		imports += "import " + name + "\n"
	}
	if proof != "" {
		ms = append(ms, check.Module{Name: "Proof", Source: imports + proofSource(proof, "")}, auditModule(true, namespaces, agreements...))
	}
	return ms, nil
}

func helperModuleName(i int) string {
	if i == 0 {
		return "HelperProof"
	}
	return fmt.Sprintf("HelperProof%d", i)
}

func uniqueImports(header string) string {
	var b strings.Builder
	seen := make(map[string]bool)
	for line := range strings.SplitSeq(header, "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 {
			continue
		}
		if len(fields) == 2 && fields[0] == "import" {
			if seen[fields[1]] {
				continue
			}
			seen[fields[1]] = true
		}
		b.WriteString(line + "\n")
	}
	return b.String()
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
	nested := inNamespace("Proof", "open _root_."+ns+".Contract\n"+body)
	return header + inNamespace(ns, nested+"export Proof (proved)\n")
}

func auditModule(withProof bool, helpers []string, agreements ...string) check.Module {
	return auditModuleFor(withProof, "", helpers, agreements...)
}

func auditModuleFor(withProof bool, coverage string, helpers []string, agreements ...string) check.Module {
	var imports string
	if withProof {
		imports = "import Contract\nimport Proof\n"
	} else {
		agreements = auditPaths(agreements, helpers)
		helpers = nil
	}

	header := "import Model\n" + imports
	goals, terms := []string{"Agreement"}, []string{"validated"}
	if withProof && coverage != "" {
		goals = append(goals, coverage)
		terms = append(terms, "_root_.Proof.proved")
	} else if withProof {
		goals = append(goals, "Contract.Contract")
		terms = append(terms, "Proof.proved")
	}
	// Every translated callee contributes an agreement, but only bound
	// helpers contribute a contract theorem.
	for _, ns := range auditPaths(agreements, helpers) {
		goals = append(goals, ns+".Agreement")
		terms = append(terms, ns+".validated")
		if slices.Contains(helpers, ns) {
			goals = append(goals, ns+".Contract.Contract")
			terms = append(terms, ns+".Proof.proved")
		}
	}
	goal := strings.Join(goals, " ∧ ")
	if coverage != "" {
		// Authored notation cannot replace conjunction in a coverage audit.
		// Refer to the verifier-owned definition rather than Contract.Contract.
		goal = goals[len(goals)-1]
		for i := len(goals) - 2; i >= 0; i-- {
			goal = "_root_.And (" + goals[i] + ") (" + goal + ")"
		}
	}
	rhs := strings.Join(terms, ", ")
	if len(terms) > 1 {
		rhs = "⟨" + rhs + "⟩"
	}
	return check.Module{
		Name: "Audit",
		Source: header + "\ntheorem checked : " + goal +
			" := " + rhs + "\n#print axioms checked\n",
	}
}

func auditPaths(agreements, helpers []string) []string {
	paths := slices.Clone(agreements)
	for _, ns := range helpers {
		if !slices.Contains(paths, ns) {
			paths = append(paths, ns)
		}
	}
	return paths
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
