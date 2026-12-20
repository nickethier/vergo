package core

import (
	_ "embed"
	"fmt"
	"slices"
	"strings"
)

//go:embed Interpreter.lean
var interpreter string

//go:embed Rune.lean
var runeSupport string

//go:embed Panic.lean
var panicSupport string

// A view carries the checked Lean boundary and executable rendering state.
type view struct {
	closedIntegers                                  bool
	emitted                                         RenderInterface // Populated during emission without changing the frozen plan.
	summary                                         effectSummary
	p                                               *Program
	records                                         map[string]leanRecord
	machine                                         bool
	encoding                                        resultEncoding
	signed, words, mixed, checkedIndices            bool
	names, arguments, slots, slotTypes, resultTypes []string
	bind, slotBind, out, timeout, budget            string
	calls                                           []callInterface
	tables                                          map[string]string
	values                                          map[string]RenderValue
	self                                            callInterface
	acyclicCalls, orderedCalls                      map[int]string
	callBindings                                    map[int]string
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

// Render validates and plans the requested proof surface before emitting Lean.
func Render(p *Program, kind string) (string, error) {
	body, _, err := RenderWithInterface(p, kind)
	return body, err
}

// A callee may allocate a local array while exposing only scalar values.
// Keep the scalar representation consistent across that call boundary.
func typedCollectionGraph(p *Program) bool {
	return p.typedCollections() || slices.ContainsFunc(p.Callees, typedCollectionGraph)
}

// RenderWithInterface returns the model and the checked interface it implements.
func RenderWithInterface(p *Program, kind string) (string, RenderInterface, error) {
	p, err := validatedProjection(p)
	if err != nil {
		return "", RenderInterface{}, err
	}
	if p.HasStorage() {
		return renderStorage(p, kind)
	}
	projection, ok := contractProjection(p, kind)
	if !ok {
		return "", RenderInterface{}, fmt.Errorf("signature or loop state incompatible with %s", kind)
	}
	records, declarations := recordLayout(p, projection)
	// Generic loops use machine integers even without records or typed slices.
	// Select the representation before planning children so total helpers
	// receive the same signed and BitVec domains as their caller.
	machine := (p.genericLoop() || records != nil || typedCollectionGraph(p)) && projection == autoProjection
	mixed := !machine && mixedGraph(p)
	plan, err := planUnit(p, "", planPolicy{
		// Named contracts prove representability of intermediate indices.
		// Propagate their proof surface through helper calls, never into
		// auto rendering or the Go evaluator.
		checkedIndices: projection == indexProjection,
		tagged:         projection == scalarProjection, records: records, machine: machine,
		mixed: mixed, words: wordGraph(p),
		localWidths: needsSignedGraph(p, mixed, machine),
	})
	if err != nil {
		return "", RenderInterface{}, err
	}
	plan.layout.closedIntegers = plan.layout.integerPilot()
	body, v, err := emitUnit(plan)
	if err != nil {
		return "", RenderInterface{}, err
	}
	support := interpreterFor(p)
	if v.closedIntegers {
		support += "\n" + integerSupport
	}
	if plan.needsPanicSupport() {
		support += "\n" + panicSupport
		if p.writerFault() || slices.ContainsFunc(p.Callees, (*Program).writerFault) {
			support += "\n" + executionLean
		}
		if p.FailureState && plan.layout.encoding == panicResult {
			support += `
inductive Vergo.MemoryOutcome (α σ : Type) where
  | done (value : α)
  | panic (state : σ)
  deriving DecidableEq, Repr

def Vergo.Outcome.bindOr (result : Vergo.Outcome β) (next : β → α) (failure : α) : α :=
  match result with
  | .done x => next x
  | .panic => failure

theorem Vergo.Outcome.eval_bindOr (result : Vergo.Outcome β) (next : β → Vergo.Code α) (failure : α) :
    Vergo.eval (Vergo.Outcome.check result next failure) =
      Vergo.Outcome.bindOr result (fun x => Vergo.eval (next x)) failure := by
  cases result <;> rfl
`
		}
		if plan.layout.encoding == optionalResult {
			support += `
def Vergo.Outcome.toOption (outcome : Vergo.Outcome α) : Option α :=
  match outcome with
  | .done x => some x
  | .panic => none
`
		}
	}
	return support + "\n" + declarations + body, v.emitted, nil
}

func interpreterFor(roots ...*Program) string {
	if slices.ContainsFunc(roots, usesRune) {
		return interpreter + "\n" + runeSupport
	}
	return interpreter
}

func usesRune(p *Program) bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == "decode-rune" || e.Op == "next-offset" }) || slices.ContainsFunc(p.Callees, usesRune)
}

func emitUnit(plan *renderPlan) (string, *view, error) {
	v := plan.layout
	v.emitted = plan.abi
	p := v.p
	if v.encoding == panicResult {
		v.callBindings = make(map[int]string)
	}
	var b strings.Builder
	// Lean's deriving handlers can resolve a constructor against a child
	// namespace with the enclosing namespace's name. Derive before children.
	if plan.earlyStep {
		b.WriteString(v.stepDeclaration())
	}
	for i, child := range plan.children {
		ns := CalleeNamespace(i)
		body, nested, err := emitUnit(child)
		if err != nil {
			return "", nil, err
		}
		v.emitted.Callees = append(v.emitted.Callees, nested.emitted)
		fmt.Fprintf(&b, "namespace %s\n%s\nend %s\n", ns, body, ns)
	}
	limit := "Nat"
	if v.signed {
		limit = "Int"
	}
	fmt.Fprintf(&b, "def indexLimit : %s := %d\n", limit, uint64(1)<<(p.Bits-1))
	b.WriteString(plan.tableDefs)
	body := v.render(plan.earlyStep)
	// The executable lowering identifies the legacy wrapped midpoint. Check
	// that the same sum is not also observed as an ordinary signed value.
	v.effects(p.Entry)
	v.effects(p.Step)
	if v.err != nil {
		return "", nil, v.err
	}
	return b.String() + body, &v, nil
}

func (v *view) callABI(e *Expr) callInterface {
	if e.ID == selfCallee {
		return v.self
	}
	return v.calls[e.ID]
}
