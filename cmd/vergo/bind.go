package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
)

// A profile chooses an interface for a proof. Render checks the actual
// signature and loop state before the contract is bound to the program.
func contractKind(profile, spec string, p *core.Program) (string, error) {
	switch profile {
	case "ordered":
		switch spec {
		case "sorted", "lex", "binary", "less", "compare", "add64", "choose-pivot":
			return spec, nil
		}
	case "mutable":
		switch spec {
		case "reverse", "reverse-range", "break-patterns", "insertion", "partial-insertion", "partition-equal", "partition", "sift-down", "heap-sort", "pdqsort", "sort",
			"insertion-by-key", "partial-insertion-by-key", "partition-equal-by-key", "partition-by-key", "sift-down-by-key", "heap-sort-by-key", "pdqsort-by-key", "sort-by-key",
			"swap-range", "rotate", "insertion-stable-by-key", "sym-merge-by-key", "stable-by-key", "sort-stable-by-key":
			return spec, nil
		}
	case "slice-index":
		return "index", nil
	case "scan":
		switch spec {
		case "equal", "index", "contains", "min", "max":
			return spec, nil
		case "":
			// Model-only requests don't assert any particular contract. Min and Max
			// share the same interface. The operation comes from the program.
			if len(p.Inputs) == 1 {
				return "min", nil
			}
			if len(p.Inputs) == 2 && p.Inputs[1] == "[]uint64" {
				return "equal", nil
			}
			if slices.Equal(p.Results, []string{"bool"}) {
				return "contains", nil
			}
			return "index", nil
		}
	default:
		return profile, nil
	}
	return "", fmt.Errorf("unsupported %s specification %q", profile, spec)
}

type dependency struct {
	p              *core.Program
	ns, kind, name string
}

type calleePath struct {
	p  *core.Program
	ns string
}

func calleePaths(p *core.Program, prefix string) []calleePath {
	out := pathsBelow(p, prefix)
	if prefix == "" {
		if shared := core.SharedCopies(p); len(shared) != 0 {
			out = slices.DeleteFunc(out, func(c calleePath) bool { return core.InSharedCopy(shared, c.ns) })
		}
	}
	return out
}

func pathsBelow(p *core.Program, prefix string) []calleePath {
	var out []calleePath
	for i, q := range p.RenderedCallees() {
		if q.Shortened() {
			continue
		}
		ns := prefix + core.CalleeNamespace(i)
		out = append(out, calleePath{q, ns})
		out = append(out, pathsBelow(q, ns+".")...)
	}
	return out
}

func agreementPaths(p *core.Program) []string {
	var out []string
	for _, d := range calleePaths(p, "") {
		out = append(out, d.ns)
	}
	return out
}

// Machine dispatch has a top-level agreement. Each selected transition and
// its callees also have independent agreements inside the transition namespace.
func (a request) rootAgreements(roots []*core.Program) []string {
	if a.machine == "" {
		return agreementPaths(roots[0])
	}
	var paths []string
	for _, root := range roots {
		ns := "Machine." + core.TransitionNamespace(root)
		paths = append(paths, ns)
		for _, child := range calleePaths(root, ns+".") {
			paths = append(paths, child.ns)
		}
	}
	return paths
}

// Select the actual callee from the same SSA graph as the caller.
func helperFor(kind string, p *core.Program, m evidence.Manifest, checking bool) (dependency, error) {
	var d dependency
	switch kind {
	case "sequence":
		if len(p.Callees) != 1 {
			return d, errors.New("expected one transfer callee")
		}
		q := p.Callees[0]
		return dependency{q, core.CalleeNamespace(0), "move", q.Function}, nil
	case "contains", "lower-bound":
		if len(p.Callees) == 0 {
			return d, nil
		}
		q := p.Callees[0]
		if kind == "contains" {
			return dependency{q, core.CalleeNamespace(0), "index", q.Function}, nil
		}
		return dependency{q, core.CalleeNamespace(0), "midpoint", q.Function}, nil
	case "insertion-by-key", "insertion-stable-by-key", "partial-insertion-by-key", "partition-equal-by-key", "partition-by-key", "sift-down-by-key":
		for id, q := range p.Callees {
			if comparison(q) {
				return dependency{q, core.CalleeNamespace(id), "less-by-key", "the comparison"}, nil
			}
		}
		return d, errors.New("missing comparison")
	case "choose-pivot":
		for _, d := range calleePaths(p, "") {
			if d.p.Package == "cmp" && d.p.Function == "Less" && d.p.Bits == p.Bits {
				return dependency{d.p, d.ns, "less", "cmp.Less"}, nil
			}
		}
		return d, errors.New("missing cmp.Less for target width")
	case "binary", "sorted", "lex", "insertion", "partial-insertion", "partition-equal", "partition", "sift-down":
		name, spec := "Less", "less"
		if kind == "lex" {
			name, spec = "Compare", "compare"
		}
		if checking && !slices.ContainsFunc(m.Packages, func(pkg evidence.Package) bool {
			return pkg.ImportPath == p.Package && slices.Contains(pkg.Imports, "cmp")
		}) {
			return d, errors.New("missing cmp import in source manifest")
		}
		for id, q := range p.Callees {
			if q.Package == "cmp" && q.Function == name && q.Bits == p.Bits {
				return dependency{q, core.CalleeNamespace(id), spec, "cmp." + name}, nil
			}
		}
		return d, fmt.Errorf("missing cmp.%s for target width", name)
	}
	return d, nil
}

// comparison reports whether p is a comparison that slices.SortFunc can call.
func comparison(p *core.Program) bool {
	return slices.Equal(p.Inputs, []string{"uint64", "uint64"}) && slices.Equal(p.Results, []string{"int"})
}

func directHelpersFor(kind string, p *core.Program, m evidence.Manifest, checking bool) ([]dependency, error) {
	if kind == "pdqsort" || kind == "pdqsort-by-key" {
		return pdqsortHelpers(p)
	}
	if kind == "sort-by-key" || kind == "sort-stable-by-key" {
		name, spec := "pdqsortCmpFunc", "pdqsort-by-key"
		if kind == "sort-stable-by-key" {
			name, spec = "stableCmpFunc", "stable-by-key"
		}
		for _, path := range calleePaths(p, "") {
			if path.p.Package == "slices" && path.p.Function == name {
				return []dependency{{path.p, path.ns, spec, "slices." + name}}, nil
			}
		}
		return nil, fmt.Errorf("missing slices.%s", name)
	}
	if kind == "rotate" || kind == "sym-merge-by-key" || kind == "stable-by-key" {
		return stableHelpers(kind, p)
	}
	if kind == "sort" {
		for i, q := range p.Callees {
			if q.Package == p.Package && q.Function == "pdqsortOrdered" {
				return []dependency{{q, core.CalleeNamespace(i), "pdqsort", q.Package + "." + q.Function}}, nil
			}
		}
		return nil, errors.New("missing same-package pdqsortOrdered")
	}
	if kind == "heap-sort" || kind == "heap-sort-by-key" {
		name, spec := "siftDownOrdered", "sift-down"
		if kind == "heap-sort-by-key" {
			name, spec = "siftDownCmpFunc", "sift-down-by-key"
		}
		for i, q := range p.Callees {
			if q.Package != p.Package || q.Function != name {
				continue
			}
			ns := core.CalleeNamespace(i)
			return []dependency{{q, ns, spec, q.Package + "." + q.Function}}, nil
		}
		return nil, fmt.Errorf("missing slices.%s", name)
	}
	d, err := helperFor(kind, p, m, checking)
	if err != nil || d.p == nil {
		return nil, err
	}
	return []dependency{d}, nil
}

// stableHelpers finds what the parts of slices.SortStableFunc call.
func stableHelpers(kind string, p *core.Program) ([]dependency, error) {
	specs := map[string]map[string]string{
		"rotate":           {"swapRangeCmpFunc": "swap-range"},
		"sym-merge-by-key": {"rotateCmpFunc": "rotate", "": "less-by-key"},
		"stable-by-key":    {"insertionSortCmpFunc": "insertion-stable-by-key", "symMergeCmpFunc": "sym-merge-by-key"},
	}[kind]
	var deps []dependency
	for i, q := range p.Callees {
		name := q.Function
		if comparison(q) {
			name = ""
		} else if q.Package != p.Package {
			continue
		}
		if spec := specs[name]; spec != "" {
			deps = append(deps, dependency{q, core.CalleeNamespace(i), spec, q.Package + "." + q.Function})
		}
	}
	if len(deps) != len(specs) {
		return nil, fmt.Errorf("missing a helper of slices.%s", p.Function)
	}
	return deps, nil
}

func pdqsortHelpers(p *core.Program) ([]dependency, error) {
	specs := map[string]string{
		"insertionSortOrdered": "insertion", "heapSortOrdered": "heap-sort",
		"breakPatternsOrdered": "break-patterns", "choosePivotOrdered": "choose-pivot",
		"reverseRangeOrdered": "reverse-range", "partialInsertionSortOrdered": "partial-insertion",
		"partitionEqualOrdered": "partition-equal", "partitionOrdered": "partition",
	}
	if p.Function == "pdqsortCmpFunc" {
		// The choice of a pivot has no proof here, because it holds for any comparison.
		specs = map[string]string{
			"insertionSortCmpFunc": "insertion-by-key", "heapSortCmpFunc": "heap-sort-by-key",
			"breakPatternsCmpFunc": "break-patterns", "choosePivotCmpFunc": "choose-pivot",
			"reverseRangeCmpFunc": "reverse-range", "partialInsertionSortCmpFunc": "partial-insertion-by-key",
			"partitionEqualCmpFunc": "partition-equal-by-key", "partitionCmpFunc": "partition-by-key",
		}
	}
	var deps []dependency
	for i, q := range p.Callees {
		spec := ""
		if q.Package == p.Package {
			spec = specs[q.Function]
		} else if q.Package == "cmp" && q.Function == "Less" {
			spec = "less"
		} else if comparison(q) {
			spec = "less-by-key"
		}
		if spec != "" {
			deps = append(deps, dependency{q, core.CalleeNamespace(i), spec, q.Package + "." + q.Function})
		}
	}
	if len(deps) != len(specs)+1 {
		return nil, errors.New("missing required pdqsort helper")
	}
	return deps, nil
}

// Walk in preorder for proof flag binding. A shared callee is checked at
// each distinct model namespace where its translation was emitted.
func helpersFor(kind string, p *core.Program, m evidence.Manifest, checking bool) ([]dependency, error) {
	byKey := strings.HasSuffix(kind, "-by-key")
	allPivotLeaves := kind == "pdqsort" || kind == "sort"
	var deps []dependency
	var walk func(string, *core.Program, string) error
	walk = func(kind string, p *core.Program, prefix string) error {
		if byKey && kind == "choose-pivot" {
			return nil // The proof holds for every comparison.
		}
		children, err := directHelpersFor(kind, p, m, checking)
		if err != nil {
			return err
		}
		if allPivotLeaves && kind == "choose-pivot" {
			children = nil
			for _, d := range calleePaths(p, "") {
				if d.p.Package == "cmp" && d.p.Function == "Less" && d.p.Bits == p.Bits {
					children = append(children, dependency{d.p, d.ns, "less", "cmp.Less"})
				}
			}
		}
		for _, child := range children {
			child.ns = prefix + child.ns
			deps = append(deps, child)
			if err := walk(child.kind, child.p, child.ns+"."); err != nil {
				return err
			}
		}
		return nil
	}
	err := walk(kind, p, "")
	return deps, err
}

func helperKey(i int) string {
	if i == 0 {
		return "helper_"
	}
	return fmt.Sprintf("helper%d_", i)
}

// Follow each namespace boundary rather than matching a nested callee's end.
func helperModel(model, path string) (string, error) {
	for ns := range strings.SplitSeq(path, ".") {
		var depth, offset int
		start, end := -1, -1
		for line := range strings.SplitSeq(model, "\n") {
			next := offset + len(line) + 1
			switch {
			case strings.HasPrefix(line, "namespace "):
				if depth == 0 && line == "namespace "+ns {
					start = next
				}
				depth++
			case strings.HasPrefix(line, "end "):
				depth--
				if depth == 0 && start >= 0 {
					end = offset
				}
			}
			if end >= 0 {
				break
			}
			offset = next
		}
		if end < 0 {
			return "", fmt.Errorf("missing callee model %s", path)
		}
		model = model[start:end]
	}
	return model, nil
}

func recordModel(r map[string]any, prefix string, p *core.Program, source string) error {
	raw, _ := json.Marshal(p)
	r[prefix+"ir_sha256"] = digest(raw)
	out := strings.Join(p.Results, ", ")
	if len(p.Results) > 1 {
		out = "(" + out + ")"
	}
	r[prefix+"specialization"] = "(" + strings.Join(p.Inputs, ", ") + ") " + out
	if len(p.TypeArgs) > 0 {
		r[prefix+"type_args"] = p.TypeArgs
	}
	return recordCertificate(r, prefix, source)
}

// Bind the ordered selection, plus stable per-method digests for replay.
func recordMachine(r map[string]any, roots []*core.Program, source string) error {
	raw, err := json.Marshal(roots)
	if err != nil {
		return err
	}
	r["ir_sha256"] = digest(raw)
	hashes := map[string]string{}
	for _, p := range roots {
		data, err := json.Marshal(p)
		if err != nil {
			return err
		}
		hashes[p.Function] = digest(data)
	}
	r["method_ir_sha256"] = hashes
	return recordCertificate(r, "", source)
}

func recordCertificate(r map[string]any, prefix, source string) error {
	i := strings.LastIndex(source, "-- Agreement certificate")
	if i < 0 {
		return errors.New("missing agreement certificate")
	}
	r[prefix+"model_sha256"] = digest([]byte(source[:i]))
	r[prefix+"certificate_sha256"] = digest([]byte(source[i:]))
	return nil
}

func readProof(path, key string, r map[string]any) (string, error) {
	if path == "" {
		return "", nil
	}
	b, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	if strings.TrimSpace(string(b)) == "" {
		return "", fmt.Errorf("empty proof %q", path)
	}
	r[key] = digest(b)
	return string(b), nil
}

func (a request) bind(p *core.Program, model, kind string, deps []dependency, r map[string]any, agreements []string) ([]check.Module, error) {
	proof, err := readProof(a.proof, "proof_sha256", r)
	if err != nil {
		return nil, err
	}
	paths, err := helperProofPaths(a.helpers, deps)
	if err != nil {
		return nil, err
	}
	var spec string
	switch {
	case strings.HasSuffix(a.contract, ".lean"):
		if a.action == "witness" {
			return nil, errors.New("witness requires a scalar JSON contract")
		}
		data, err := os.ReadFile(a.contract)
		if err != nil {
			return nil, err
		}
		spec = string(data)
		if strings.TrimSpace(spec) == "" {
			return nil, errors.New("empty Lean contract")
		}
		r["contract_sha256"] = digest(data)
	case a.contract != "":
		data, err := os.ReadFile(a.contract)
		if err != nil {
			return nil, err
		}
		if len(p.Results) != 1 {
			return nil, errors.New("scalar JSON contracts require exactly one result")
		}
		c, err := check.DecodeSignature(data, p.Inputs, p.Results[0])
		if err != nil {
			return nil, err
		}
		r["contract_sha256"] = digest(data)
		var witness []uint64
		if a.action == "witness" {
			witness, err = evalWitness(p, a.input, r)
			if err != nil {
				return nil, err
			}
			proof = "decide"
		}
		spec, proof = jsonContract(c, kind, proof, witness)
	case a.action != "validate" && (a.profile == "lower-bound" || a.profile == "move" || a.profile == "sequence" || a.spec != ""):
		spec, err = contracts.Source(kind)
		if err != nil {
			return nil, err
		}
		r["contract_sha256"] = digest([]byte(spec))
	}
	helpers := make([]helperModule, len(deps))
	for i, d := range deps {
		h := &helpers[i]
		h.ns = d.ns
		if spec != "" {
			h.contract, err = contracts.Source(d.kind)
			if err != nil {
				return nil, err
			}
			r[helperKey(i)+"contract_sha256"] = digest([]byte(h.contract))
		}
		if len(paths) > 0 {
			h.proof, err = readProof(paths[i], helperKey(i)+"proof_sha256", r)
			if err != nil {
				return nil, err
			}
		}
	}
	return project(p.Bits, model, spec, proof, helpers, a.action == "validate", agreements...)
}

// Resolve names against the actual proof graph, not the order of call sites.
func helperProofPaths(flags []string, deps []dependency) ([]string, error) {
	if len(flags) == 0 {
		return nil, nil
	}
	expected := make(map[string]bool)
	for _, d := range deps {
		expected[d.kind] = true
	}
	named := make(map[string]string)
	for _, flag := range flags {
		kind, path, ok := strings.Cut(flag, "=")
		if !ok || !expected[kind] {
			continue // A positional filename may itself contain '='.
		}
		if path == "" || named[kind] != "" {
			return nil, fmt.Errorf("empty or duplicate -helper-proof for %s", kind)
		}
		named[kind] = path
	}
	if len(named) == 0 {
		if len(flags) != len(deps) {
			return nil, fmt.Errorf("expected %d -helper-proof arguments, got %d", len(deps), len(flags))
		}
		return flags, nil
	}
	if len(named) != len(flags) {
		return nil, errors.New("cannot mix positional and named -helper-proof arguments or name an unknown helper")
	}
	paths := make([]string, len(deps))
	for i, d := range deps {
		path, ok := named[d.kind]
		if !ok {
			return nil, fmt.Errorf("supply -helper-proof %s=FILE for %s", d.kind, d.name)
		}
		paths[i] = path
	}
	return paths, nil
}

// JSON compatibility for the two user-specified contract profiles. Scalar
// fragments historically received names for their arguments and bounds.
// Full Lean modules introduce their own binders.
func jsonContract(c check.Contract, kind, proof string, witness []uint64) (string, string) {
	var bind, pre, call strings.Builder
	var args, hyps []string
	for i, t := range c.Inputs {
		x := fmt.Sprintf("x%d", i)
		call.WriteString(" " + x)
		if witness != nil {
			fmt.Fprintf(&bind, "let %s : Nat := %d; ", x, witness[i])
			continue
		}
		bound := "< 18446744073709551616"
		switch t {
		case "bool":
			bound = "≤ 1"
		case "uint8":
			bound = "< 256"
		}
		fmt.Fprintf(&bind, "∀ %s : Nat, ", x)
		fmt.Fprintf(&pre, "%s %s → ", x, bound)
		args = append(args, x)
		hyps = append(hyps, fmt.Sprintf("h%d", i))
	}
	post := "let out := implementation" + call.String() + "; (" + c.Post + ")"
	if kind == "byte-loop" {
		post = "∃ out, implementation" + call.String() + " = some out ∧ (" + c.Post + ")"
	} else if witness != nil {
		post = "¬ (" + post + ")"
	} else if header, _ := splitImports(proof); header == "" && proof != "" && len(args) > 0 {
		proof = "intro " + strings.Join(append(args, hyps...), " ") + "\n" + proof
	}
	return "import Model\n\ndef Contract : Prop :=\n  " + bind.String() + pre.String() + post + "\n", proof
}

func evalWitness(p *core.Program, input string, r map[string]any) ([]uint64, error) {
	xs, err := check.Inputs(input)
	if err != nil {
		return nil, err
	}
	values := make([]core.Value, len(xs))
	encoded := make([]string, len(xs))
	for i, x := range xs {
		values[i].Word = x
		encoded[i] = strconv.FormatUint(x, 10)
	}
	r["inputs"] = encoded
	out, err := core.Eval(p, values)
	switch {
	case errors.Is(err, core.ErrDivideByZero):
		r["ir_outcome"] = "divideByZero"
	case err != nil:
		return nil, err
	case p.Results[0] == "bool":
		r["ir_outcome"] = out[0].Word == 1
	default:
		r["ir_outcome"] = strconv.FormatUint(out[0].Word, 10)
	}
	return xs, nil
}
