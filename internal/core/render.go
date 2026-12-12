package core

import (
	_ "embed"
	"fmt"
	"slices"
	"strings"
)

//go:embed Interpreter.lean
var interpreter string

//go:embed Panic.lean
var panicSupport string

// A view carries the checked Lean boundary and executable rendering state.
type view struct {
	p                                               *Program
	records                                         map[string]leanRecord
	machine                                         bool
	encoding                                        resultEncoding
	signed, words, mixed                            bool
	names, arguments, slots, slotTypes, resultTypes []string
	bind, slotBind, out, timeout, budget            string
	calls                                           []callInterface
	tables                                          map[string]string
	acyclicCalls, orderedCalls                      map[*Expr]string
	callBindings                                    map[*Expr]string
	mid, wrapped, partial                           *Expr
	binding, bindingProof                           string
	err                                             error
}

func (v *view) reject(msg string) {
	if v.err == nil {
		v.err = fmt.Errorf("%s: %s", v.p.Function, msg)
	}
}
func numbered(prefix string, n int) []string {
	a := make([]string, n)
	for i := range a {
		a[i] = fmt.Sprintf("%s%d", prefix, i)
	}
	return a
}
func binder(names []string, t string) string {
	if len(names) == 0 {
		return ""
	}
	return " (" + strings.Join(names, " ") + " : " + t + ")"
}

// Render validates a requested proof surface once. Recursive lowering only
// receives typed programs and representations, never specification names.
func Render(p *Program, kind string) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	if !compatible(p, kind) {
		return "", fmt.Errorf("signature or loop state incompatible with %s", kind)
	}
	records, declarations := recordLayout(p, kind)
	machine := records != nil && kind == "auto"
	mixed := !machine && mixedGraph(p)
	words := !mixed && wordGraph(p)
	body, v, err := unit(p, kind == "scalar", words, mixed, "", records, machine)
	if err != nil {
		return "", err
	}
	support := interpreter
	if v.encoding == panicResult {
		support += "\n" + panicSupport
	}
	return support + "\n" + declarations + body, nil
}

func unit(p *Program, tagged, words, mixed bool, path string, records map[string]leanRecord, machine bool) (string, *view, error) {
	// Writable units already use signed indices. A mixed-width helper need
	// not change the arithmetic or guards in its caller or sibling proofs.
	if p.Writable && !mixedUnit(p) {
		mixed = false
	}
	v, err := layout(p, tagged, words, mixed, records, machine)
	if err != nil {
		return "", nil, err
	}
	var b strings.Builder
	// Lean's deriving handlers can resolve a constructor against a child
	// namespace with the enclosing namespace's name. Derive before children.
	earlyStep := path != "" && len(p.Callees) != 0
	if earlyStep {
		b.WriteString(v.stepDeclaration())
	}
	for i, q := range p.Callees {
		ns := CalleeNamespace(i)
		body, child, err := unit(q, false, words, mixed || (!machine && mixedGraph(q)), path+ns+".", records, machine)
		if err != nil {
			return "", nil, err
		}
		ref := ns
		if path != "" {
			ref = "_root_." + path + ns
		}
		abi := callInterface{ns: ref, encoding: child.encoding, padding: len(child.names) > len(q.Inputs)}
		if !v.accepts(child) {
			return "", nil, fmt.Errorf("%s: incompatible call to %s", p.Function, q.Function)
		}
		fmt.Fprintf(&b, "namespace %s\n%s\nend %s\n", ns, body, ns)
		v.calls = append(v.calls, abi)
	}
	limit := "Nat"
	if v.signed {
		limit = "Int"
	}
	fmt.Fprintf(&b, "def indexLimit : %s := %d\n", limit, uint64(1)<<(p.Bits-1))
	tables, defs := tableDefs(p)
	v.tables = tables
	b.WriteString(defs)
	if p.Writable {
		v.orderedCalls = make(map[*Expr]string)
		v.numberCalls(p.Entry)
		v.numberCalls(p.Step)
	}
	body := v.render(earlyStep)
	v.effects(p.Entry, map[*Expr]bool{})
	v.effects(p.Step, map[*Expr]bool{})
	if v.err != nil {
		return "", nil, v.err
	}
	return b.String() + body, v, nil
}

func (v *view) callABI(e *Expr) callInterface {
	if e.ID == selfCallee {
		return callInterface{encoding: optionalResult}
	}
	return v.calls[e.ID]
}

func (v *view) accepts(child *view) bool {
	q := child.p
	switch child.encoding {
	case stepResult:
		return v.encoding == stepResult && v.p.Step == nil && q.Step != nil && slices.Equal(q.Inputs, []string{"[]uint64", "uint64"}) && slices.Equal(q.Results, []string{"int"})
	case optionalResult:
		if v.acyclicCalls != nil && child.acyclicCalls != nil {
			return slices.Equal(v.types(q.Inputs), child.types(q.Inputs)) && slices.Equal(v.types(q.Results), child.types(q.Results))
		}
		if v.p.Writable && (q.Writable || acyclicSignedSlice(q)) {
			return slices.Equal(v.types(q.Inputs), child.types(q.Inputs)) && slices.Equal(v.types(q.Results), child.types(q.Results))
		}
		return v.encoding == optionalResult && v.p.Step != nil && q.Step == nil && every(q.Inputs, "int")
	case panicResult:
		if v.encoding != panicResult {
			return false
		}
		fallthrough
	case directResult:
		return len(child.names) == len(q.Inputs) && slices.Equal(v.types(q.Inputs), child.types(q.Inputs)) && slices.Equal(v.types(q.Results), child.types(q.Results))
	}
	return false
}
