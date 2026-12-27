package core

import (
	"fmt"
	"slices"
	"strings"
)

// A named contract selects an admissible projection of the validated
// program. Keep the profile and its shape check together so a new proof
// cannot accidentally opt into a different integer domain.
type proofProjection uint8

const (
	autoProjection proofProjection = iota
	plainProjection
	scalarProjection
	poolProjection
	indexProjection
)

func contractProjection(p *Program, spec string) (proofProjection, bool) {
	if spec == "auto" {
		return autoProjection, true
	}
	if p.HasUnwind() || p.hasMemory() || p.takesFuel() || typedCollectionGraph(p) || p.usesFloats() {
		return 0, false
	}
	sig := func(in, out string) bool {
		return strings.Join(p.Inputs, ",") == in && strings.Join(p.Results, ",") == out
	}
	loop, calls := p.Step != nil, len(p.Callees)
	scan := slices.Equal(p.Slots, []string{"int"}) || slices.Equal(p.Slots, []string{"int", "uint64"})
	search := slices.Equal(p.Slots, []string{"int", "int"})
	switch strings.TrimSuffix(spec, "-by-key") {
	case "sort":
		return indexProjection, p.Writable && !loop && sig("[]uint64", "[]uint64")
	case "sort-stable":
		return indexProjection, p.Writable && !loop && sig("[]uint64", "[]uint64")
	case "swap-range":
		return indexProjection, p.Writable && calls == 0 && sig("[]uint64,int,int,int", "[]uint64") && slices.Equal(p.Slots, []string{"int", "[]uint64"})
	case "rotate":
		return indexProjection, calls == 1 && hasWritableCallees(p) && sig("[]uint64,int,int,int", "[]uint64") && slices.Equal(p.Slots, []string{"int", "int", "[]uint64"})
	case "sym-merge":
		return indexProjection, p.Recursive && generalWindow(p) && calls == 2 && hasWritableCallees(p) && sig("[]uint64,int,int,int", "[]uint64")
	case "stable":
		return indexProjection, generalWindow(p) && calls == 2 && hasWritableCallees(p) && sig("[]uint64,int", "[]uint64")
	case "pdqsort":
		return indexProjection, p.Recursive && p.Writable && loop && sig("[]uint64,int,int,int", "[]uint64")
	case "break-patterns":
		return indexProjection, p.Writable && loop && sig("[]uint64,int,int", "[]uint64") && scalarStateLoop(p)
	case "choose-pivot":
		return indexProjection, !p.Writable && !loop && sig("[]uint64,int,int", "int,int")
	case "partial-insertion":
		return indexProjection, threeCursorLoop(p) && calls == 1 && sig("[]uint64,int,int", "bool,[]uint64")
	case "heap-sort":
		return indexProjection, nestedHeaders(p) && hasWritableCallees(p) && sig("[]uint64,int,int", "[]uint64")
	case "sift-down":
		return indexProjection, p.Writable && p.Step != nil && calls == 1 && sig("[]uint64,int,int,int", "[]uint64")
	case "partition":
		return indexProjection, nestedHeaders(p) && calls == 1 && sig("[]uint64,int,int,int", "int,bool,[]uint64")
	case "partition-equal":
		return indexProjection, nestedHeaders(p) && calls == 1 && sig("[]uint64,int,int,int", "int,[]uint64")
	case "insertion", "insertion-stable":
		return indexProjection, nestedHeaders(p) && calls == 1 && sig("[]uint64,int,int", "[]uint64")
	case "reverse", "reverse-range":
		inputs := "[]uint64"
		if spec == "reverse-range" {
			inputs += ",int,int"
		}
		return indexProjection, p.Writable && loop && calls == 0 && sig(inputs, "[]uint64") && slices.Equal(p.Slots, []string{"int", "int", "[]uint64"})
	case "scalar":
		return scalarProjection, !loop && calls == 0 && len(p.Results) == 1 && !slices.ContainsFunc(append(slices.Clone(p.Inputs), p.Results...), func(t string) bool { return t != "bool" && t != "uint64" })
	case "byte-loop":
		return plainProjection, loop && calls == 0 && p.byteLoopLayout(p.Slots)
	case "move":
		return poolProjection, !loop && calls == 0 && transferShape(p) && sig(p.Inputs[0]+",uint64", p.Inputs[0]+",bool")
	case "sequence":
		return poolProjection, !loop && calls == 1 && transferShape(p) && sig(p.Inputs[0]+",uint64,uint64", p.Inputs[0]+",bool,bool")
	case "less":
		if spec != "less" {
			return plainProjection, !loop && sig("uint64,uint64", "int")
		}
		return plainProjection, !loop && sig("uint64,uint64", "bool")
	case "compare":
		return plainProjection, !loop && sig("uint64,uint64", "int")
	case "add64":
		return plainProjection, !loop && calls == 0 && sig("uint64,uint64,uint64", "uint64,uint64")
	case "index":
		return indexProjection, loop && scan && calls == 0 && sig("[]uint64,uint64", "int")
	case "contains":
		return indexProjection, !loop && calls == 1 && sig("[]uint64,uint64", "bool")
	case "equal":
		return indexProjection, loop && scan && calls == 0 && sig("[]uint64,[]uint64", "bool")
	case "min", "max":
		return indexProjection, loop && scan && calls == 0 && sig("[]uint64", "uint64")
	case "sorted":
		return indexProjection, loop && slices.Equal(p.Slots, []string{"int"}) && calls == 1 && sig("[]uint64", "bool")
	case "lex":
		return indexProjection, loop && slices.Equal(p.Slots, []string{"int"}) && calls == 1 && sig("[]uint64,[]uint64", "int")
	case "lower-bound":
		return indexProjection, loop && search && calls <= 1 && sig("[]uint64,uint64", "int")
	case "binary":
		return indexProjection, loop && search && calls <= 2 && sig("[]uint64,uint64", "int,bool")
	}
	return 0, false
}

type resultEncoding uint8

const (
	directResult resultEncoding = iota
	scalarResult
	stepResult
	optionalResult
	panicResult
)

type callInterface struct {
	ns       string
	encoding resultEncoding
	padding  bool
	boundary RenderInterface
}

// CalleeNamespace follows the local call graph index used by Expr.ID.
// Each nested program starts a new namespace and index space.
func CalleeNamespace(id int) string { return fmt.Sprintf("Callee%d", id) }

func scalarStateLoop(p *Program) bool {
	return p.Writable && slices.Equal(p.Slots, []string{"int", "uint64", "int", "uint", "[]uint64"})
}

func every(ts []string, t string) bool {
	for _, s := range ts {
		if s != t {
			return false
		}
	}
	return true
}

func (v *view) leanType(t string) string {
	if v.values != nil {
		if value, ok := v.values[t]; ok {
			return value.LeanType
		}
		v.reject("unplanned Go type " + t)
		return ""
	}
	return v.resolveLeanType(t)
}

func (v *view) resolveLeanType(t string) string {
	if r, ok := v.records[t]; ok {
		return r.name
	}
	if v.machine {
		if elem, ok := listElem(t); ok {
			return "List " + par(v.resolveLeanType(elem))
		}
		if key, elem, ok := mapType(t); ok {
			return "List " + par(par(v.resolveLeanType(key))+" × "+par(v.resolveLeanType(elem)))
		}
		if c, ok := collectionType(t); ok {
			elem := par(v.resolveLeanType(c.elem))
			if c.length >= 0 {
				return fmt.Sprintf("Vector %s %d", elem, c.length)
			}
			return "List " + elem
		}
		switch t {
		case errorFlag, dependencyFlag:
			return "Bool"
		case zoneType:
			return "Nat"
		case "uint8", "uint32", "uint64", "uint", "uintptr":
			return fmt.Sprintf("BitVec %d", v.width(t))
		}
	}
	switch t {
	case "float32", "float64":
		return fmt.Sprintf("BitVec %d", floatWidth(t))
	case "uint16":
		return fmt.Sprintf("BitVec %d", v.width(t))
	case "int8", "int16", "int32", "int64":
		return "Int"
	case "int":
		if v.signed {
			return "Int"
		}
		return "Nat"
	case "uint64":
		if v.words {
			return "BitVec 64"
		}
		return "Nat"
	case "uint8", "uint32", "uint", "uintptr":
		return "Nat"
	case "bool", errorFlag, dependencyFlag:
		return "Bool"
	case "[]uint64":
		return "List Nat"
	}
	v.reject("unrepresented Go type " + t)
	return ""
}
func (v *view) types(ts []string) []string {
	out := make([]string, len(ts))
	for i, t := range ts {
		out[i] = v.leanType(t)
	}
	return out
}

func bindTypes(ns, ts []string) string {
	var b strings.Builder
	for i := 0; i < len(ns); {
		j := i + 1
		for j < len(ns) && ts[j] == ts[i] {
			j++
		}
		b.WriteString(binder(ns[i:j], ts[i]))
		i = j
	}
	return b.String()
}

// Direct observations can return scalar tuples, including the empty tuple.
// Keep the historical signed slice adapter for its existing call graphs.
func indexedSliceRead(p *Program) bool {
	if p.Writable || p.Step != nil || acyclicSignedSlice(p) || slices.ContainsFunc(p.Callees, func(q *Program) bool { return q.Step != nil }) {
		return false
	}
	windows := 0
	for _, t := range p.Inputs {
		if t == "[]uint64" {
			windows++
		} else if !scalarType(t) {
			return false
		}
	}
	return windows == 1 && !slices.ContainsFunc(p.Results, func(t string) bool { return !observable(t) })
}

func acyclicSignedSlice(p *Program) bool {
	return p.Step == nil && len(p.Inputs) >= 3 && p.Inputs[0] == "[]uint64" && every(p.Inputs[1:], "int") && every(p.Results, "int")
}

// These legacy proof interfaces also determine when lowering must retain
// historical slot order and range normalization for a single header.
func (p *Program) byteLoopLayout(slots []string) bool {
	return every(slots, "uint8") && every(p.Inputs, "uint8") && slices.Equal(p.Results, []string{"uint8"})
}

func (p *Program) searchLoopLayout(slots []string) bool {
	return slices.Equal(slots, []string{"int", "int"}) &&
		slices.Equal(p.Inputs, []string{"[]uint64", "uint64"}) &&
		(slices.Equal(p.Results, []string{"int"}) || slices.Equal(p.Results, []string{"int", "bool"}))
}

func (p *Program) scanLoopLayout(slots []string) bool {
	if !slices.Equal(slots, []string{"int"}) && !slices.Equal(slots, []string{"int", "uint64"}) {
		return false
	}
	return len(p.Results) == 1 && slices.Contains([]string{"int", "uint64", "bool"}, p.Results[0]) &&
		len(p.Inputs) > 0 && p.Inputs[0] == "[]uint64" &&
		(len(p.Inputs) == 1 || len(p.Inputs) == 2 && (p.Inputs[1] == "[]uint64" || p.Inputs[1] == "uint64"))
}

// planLayout selects the compatibility adapter for the resolved representations. Scalar JSON proofs
// additionally request a tagged result and numeric boolean arguments.
// The slice proof surface retains its unused parameters for compatibility.
func planLayout(p *Program, policy planPolicy) (*view, error) {
	tagged, words, mixed, machine := policy.tagged, policy.words, policy.mixed, policy.machine
	records := policy.records
	v := &view{p: p, summary: summarizeEffects(p), records: records, machine: machine, words: words, mixed: mixed, signed: mixed, names: numbered("x", len(p.Inputs)), slots: numbered("s", len(p.Slots)), budget: "(xs.length+1)", timeout: "none"}
	v.checkedIndices = policy.checkedIndices && (p.Step != nil || policy.indexHelper || acyclicSignedSlice(p))
	invalid := func() (*view, error) {
		return nil, fmt.Errorf("%s: unsupported Lean interface (%v) %v with slots %v", p.Function, p.Inputs, p.Results, p.Slots)
	}
	seq := slices.Contains(p.Inputs, "[]uint64")
	switch {
	case p.takesFuel():
		if tagged {
			return invalid()
		}
		v.encoding, v.signed, v.machine, v.mixed = stepResult, true, true, false
		v.out, v.budget, v.timeout = "Step", "fuel", ".exhausted"
	case machine:
		if tagged || p.Step != nil {
			return invalid()
		}
		if v.summary.MayPanic && !p.HasUnwind() {
			v.encoding = panicResult
		}
		v.signed = true
	case p.Writable:
		if tagged {
			return invalid()
		}
		v.encoding = optionalResult
		v.signed = true
		v.names[0] = "xs"
		if len(v.names) >= 3 {
			v.names[1], v.names[2] = "a", "b"
		}
		if len(v.names) == 4 {
			v.names[3] = "pivot"
			if p.Recursive {
				v.names[3] = "limit"
			} else if len(p.Results) == 1 {
				v.names[3] = "first"
			}
		}
		if loop := len(v.slots) != 0; loop {
			v.slots[len(v.slots)-1] = "mem"
		}
		if threeCursorLoop(p) {
			v.slots = []string{"high", "low", "i", "count", "j", "mem"}
			v.budget = fmt.Sprintf("(%d * (xs.length + 1))", scanFuelFactor)
		} else if nestedHeaders(p) {
			if len(p.Slots) == 5 {
				v.slots = []string{"inner", "initial", "i", "j", "mem"}
			} else {
				v.slots = []string{"inner", "i", "j", "mem"}
			}
			v.budget = "((xs.length+1)^2)"
			if hasWritableCallees(p) {
				// Two descending scans need one extra visit even for an empty window.
				v.budget = "(2 * (xs.length + 1) + 1)"
			}
		} else if generalWindow(p) {
			v.budget = fmt.Sprintf("(%d * (xs.length + 1))", scanFuelFactor)
		} else if scalarStateLoop(p) {
			v.slots = []string{"i", "random", "length", "modulus", "mem"}
		} else if len(v.slots) == 3 {
			v.slots[0], v.slots[1] = "i", "j"
		}
	case tagged:
		v.signed = visitExpressions(p, func(e *Expr) bool { return e.Type == "int" })
		v.encoding = scalarResult
		v.nameTypes = slices.Repeat([]string{"Nat"}, len(v.names))
		v.out = "Outcome"
	case p.Step != nil && p.byteLoopLayout(p.Slots):
		v.signed = visitExpressions(p, func(e *Expr) bool { return e.Type == "int" })
		v.encoding = optionalResult
		v.budget = "256"
	case p.Step != nil && p.searchLoopLayout(p.Slots):
		v.signed = !v.checkedIndices
		v.encoding = optionalResult
		v.names = []string{"xs", "key"}
		v.slots = []string{"lo", "hi"}
	case acyclicSignedSlice(p), indexedSliceRead(p):
		v.encoding, v.signed = optionalResult, true
		v.acyclicCalls = make(map[int]string)
		v.names[slices.Index(p.Inputs, "[]uint64")] = "xs"
	case seq:
		if p.Step != nil {
			if !p.scanLoopLayout(p.Slots) {
				return invalid()
			}
		} else if len(p.Callees) != 1 || !slices.Equal(p.Inputs, []string{"[]uint64", "uint64"}) || !slices.Equal(p.Results, []string{"bool"}) {
			return invalid()
		}
		v.encoding = stepResult
		v.timeout = ".exhausted"
		v.names = []string{"xs", "ys"}
		v.slots = []string{"i"}
		// Keep the published reverse scan and comparator binders. Auto
		// uses signed slots even in the padded, keyed scan interface.
		reverse := p.Step != nil && signedPositions(p)
		v.signed = !v.checkedIndices || reverse
		if !reverse || len(p.Slots) != 1 || slices.Contains(p.Inputs, "uint64") {
			if reverse && v.checkedIndices {
				return invalid()
			}
			v.names = append(v.names, "key")
			v.slots = append(v.slots, "acc")
		}
		v.nameTypes = []string{"List Nat", "List Nat", "Nat"}[:len(v.names)]
		v.out = "Step"
	case p.Step != nil:
		return invalid()
	case policy.indexHelper:
		v.signed = !v.checkedIndices
		v.encoding = optionalResult
		if len(p.Inputs) == 2 {
			v.names = []string{"lo", "hi"}
		}
	default:
		v.encoding = directResult
		v.signed = mixed || policy.signed || slices.Contains(p.Results, "int") ||
			visitExpressions(p, func(e *Expr) bool { return e.Type == "int" })
		if v.summary.MayPanic && !p.HasUnwind() {
			v.encoding = panicResult
		}
		// Stable readable binders for the published proof files.
		if len(p.Inputs) > 0 && len(p.Inputs) <= 3 {
			names := []string{"x", "y", "c"}
			if transferShape(p) {
				names = []string{"p", "n", "m"}
			}
			v.names = names[:len(p.Inputs)]
		}
	}
	if p.writerFault() {
		v.encoding = directResult
		v.out = "Vergo.Failure " + par(strings.Join(v.types(p.Results), " × "))
	}
	if v.nameTypes == nil {
		v.nameTypes = v.types(p.Inputs)
	}
	v.bind = bindTypes(v.names, v.nameTypes)
	v.slotTypes = v.types(p.Slots)
	for len(v.slotTypes) < len(v.slots) {
		v.slotTypes = append(v.slotTypes, "Nat")
	}
	v.slotBind = bindTypes(v.slots, v.slotTypes)
	v.resultTypes = v.types(p.Results)
	if v.encoding == stepResult && !p.takesFuel() {
		v.resultTypes = []string{"Int"}
	}
	if v.out == "" {
		v.out = strings.Join(v.resultTypes, " × ")
		if len(v.resultTypes) == 0 {
			v.out = "Unit"
		}
		if v.encoding == panicResult {
			if p.FailureState {
				v.out = memoryOutcomeType(v.resultTypes, p.MemoryWidth())
			} else {
				v.out = "Vergo.Outcome " + par(v.out)
			}
		}
		if v.encoding == optionalResult {
			if len(p.Results) > 1 || strings.Contains(v.out, " ") {
				v.out = par(v.out)
			}
			v.out = "Option " + v.out
		}
	}
	v.arguments = slices.Clone(v.names[:len(p.Inputs)])
	if seq && !p.genericLoop() && v.encoding == stepResult && len(p.Inputs) == 2 && p.Inputs[1] == "uint64" {
		v.arguments[1] = "key"
	}
	return v, v.err
}

// The word representation propagates through calls, including helpers
// returning just one component of a larger word computation.
func wordGraph(p *Program) bool {
	if !every(p.Inputs, "uint64") || !every(p.Results, "uint64") {
		return false
	}
	if len(p.Results) > 1 {
		return true
	}
	return slices.ContainsFunc(p.Callees, wordGraph)
}

func signedPositions(p *Program) bool {
	for _, q := range p.Callees {
		if slices.Contains(q.Results, "int") {
			return true
		}
	}
	var decrements func(*Node) bool
	decrements = func(n *Node) bool {
		if n == nil {
			return false
		}
		for _, e := range n.Checks {
			if e.Type == "int" && e.Op == "-" {
				return true
			}
		}
		return decrements(n.Yes) || decrements(n.No)
	}
	return decrements(p.Entry) || decrements(p.Step)
}
