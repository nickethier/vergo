package core

import (
	_ "embed"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/contracts"
)

//go:embed Interpreter.lean
var interpreter string

//go:embed Rune.lean
var runeSupport string

//go:embed Float.lean
var floatSupport string

//go:embed FloatArith.lean
var floatArithSupport string

//go:embed FloatOrder.lean
var floatOrderSupport string

// FloatDefinitions is the meaning that models give to floating-point values and
// their arithmetic.
func FloatDefinitions() string { return floatSupport + "\n" + floatArithSupport }

//go:embed Answers.lean
var answerSupport string

//go:embed Panic.lean
var panicSupport string

// A view carries the checked Lean boundary and executable rendering state.
type view struct {
	closedIntegers                                  bool
	emitted                                         RenderInterface // Populated during emission without changing the frozen plan.
	summary                                         effectSummary
	p                                               *Program
	records                                         map[string]leanRecord
	schemas                                         map[string]Record // only while the records are declared
	machine                                         bool
	derivesLater                                    bool // see deriveCapturedLater
	encoding                                        resultEncoding
	signed, words, mixed, checkedIndices            bool
	names, arguments, slots, slotTypes, resultTypes []string
	nameTypes                                       []string // Lean types of names, including padding
	goNamed                                         bool     // inputs carry their Go names
	bind, slotBind, out, timeout, budget            string
	calls                                           []callInterface
	tables                                          map[string]string
	lookups                                         map[string]string // definitions for long lookups, by content
	texts                                           map[string]string // definitions for long constant strings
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

// returnsWords reports whether p, or a function that it calls, returns a slice of
// uint64 that comes from one of its arguments. The older interfaces for slices of
// uint64 have only numbers and Booleans as results, or the slice after writes.
func returnsWords(p *Program) bool {
	if !p.Writable && slices.Contains(p.Inputs, "[]uint64") && slices.Contains(p.Results, "[]uint64") {
		return true
	}
	return slices.ContainsFunc(p.Callees, returnsWords)
}

// RenderWithInterface returns the model and the checked interface it implements.
func RenderWithInterface(p *Program, kind string) (string, RenderInterface, error) {
	support, model, abi, err := renderParts(p, kind)
	return support + model, abi, err
}

// RenderBody is RenderWithInterface without the declarations that every model
// shares, which Support returns. It has no bodies for functions that write to
// slices of the caller.
func RenderBody(p *Program, kind string) (string, RenderInterface, error) {
	if p.HasStorage() {
		return "", RenderInterface{}, errors.New("this model has declarations of its own")
	}
	_, model, abi, err := renderParts(p, kind)
	return model, abi, err
}

// Support returns every declaration that a model can share with others.
func Support() string { return supportFor(^renderSupport(0)) }

func renderParts(p *Program, kind string) (support, model string, abi RenderInterface, err error) {
	p, err = validatedProjection(p)
	if err != nil {
		return "", "", RenderInterface{}, err
	}
	if p.HasStorage() {
		model, abi, err = renderStorage(p, kind)
		return "", model, abi, err
	}
	projection, ok := contractProjection(p, kind)
	if !ok {
		return "", "", RenderInterface{}, fmt.Errorf("signature or loop state incompatible with %s", kind)
	}
	records, declarations := recordLayout(p, projection)
	// Generic loops use machine integers even without records or typed slices.
	// Select the representation before planning children so total helpers
	// receive the same signed and BitVec domains as their caller.
	machine := (p.takesFuel() || records != nil || typedCollectionGraph(p) || returnsWords(p) || p.usesFloats() || p.World != 0 || p.reachesSteady()) && projection == autoProjection
	mixed := !machine && mixedGraph(p)
	var shared map[string]string
	if machine {
		shared = SharedCopies(p)
	}
	plan, err := planUnit(p, "", planPolicy{
		// Named contracts prove representability of intermediate indices.
		// Propagate their proof surface through helper calls, never into
		// auto rendering or the Go evaluator.
		checkedIndices: projection == indexProjection,
		tagged:         projection == scalarProjection, records: records, machine: machine,
		mixed: mixed, words: wordGraph(p),
		localWidths: needsSignedGraph(p, mixed, machine),
		// Named contracts keep the binders their published proofs expect.
		goNames: projection == autoProjection,
		shared:  shared,
	})
	if err != nil {
		return "", "", RenderInterface{}, err
	}
	later := plan.deriveCapturedLater()
	body, v, err := emitUnit(plan)
	if err != nil {
		return "", "", RenderInterface{}, err
	}
	if shared != nil {
		body = shortCertificates(body)
	}
	if p.validTimes {
		declarations += TimeDefinitions(records[timeRecord].name, p.usesDates())
	}
	return interpreterFor(plan) + "\n", declarations + body + later, v.emitted, nil
}

// Emit each declaration once, before its first use in any namespace.
func interpreterFor(plans ...*renderPlan) string {
	var needs renderSupport
	for _, plan := range plans {
		needs |= plan.support
	}
	return supportFor(needs)
}

func supportFor(needs renderSupport) string {
	support := interpreter
	if needs&supportStepwise != 0 {
		support += "\n" + stepwiseSupport
	}
	if needs&supportRune != 0 {
		support += "\n" + runeSupport
	}
	if needs&supportFloat != 0 {
		support += "\n" + floatSupport
	}
	if needs&supportSearch != 0 {
		support += "\n" + searchSupport
	}
	if needs&supportTextSearch != 0 {
		support += "\n" + textSearchSupport
	}
	if needs&supportZones != 0 {
		support += "\n" + zoneSupport
	}
	if needs&supportSort != 0 {
		support += "\n" + sortSupport
	}
	if needs&supportDigest != 0 {
		support += "\n" + digestSupport
	}
	if needs&supportDecimal != 0 {
		support += "\n" + contracts.Decimal()
	}
	if needs&supportPadded != 0 {
		support += "\n" + contracts.Padded()
	}
	if needs&supportAnswers != 0 {
		support += "\n" + answerSupport
	}
	if needs&supportRun != 0 {
		support += "\n" + fuelSupport
	}
	if needs&supportFloatArith != 0 {
		support += "\n" + floatArithSupport
	}
	if needs&supportCompact != 0 {
		support += "\n" + compactSupport
	}
	if needs&supportFloatOrder != 0 {
		support += "\n" + floatOrderSupport
	}
	if needs&supportInteger != 0 {
		support += "\n" + integerSupport
	}
	if needs&supportPanic != 0 {
		support += "\n" + panicSupport
		if needs&supportExecution != 0 {
			support += "\n" + executionLean
		}
		if needs&supportMemory != 0 {
			support += `
inductive Vergo.MemoryOutcome (α σ : Type) where
  | done (value : α)
  | panic (state : σ)
  deriving DecidableEq, Repr
`
		}
		if needs&supportBindOr != 0 {
			support += `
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
		if needs&supportOption != 0 {
			support += `
def Vergo.Outcome.toOption (outcome : Vergo.Outcome α) : Option α :=
  match outcome with
  | .done x => some x
  | .panic => none
`
		}
	}
	return support
}

func emitUnit(plan *renderPlan) (string, *view, error) {
	v := plan.layout
	v.emitted = plan.abi
	p := v.p
	if v.encoding == panicResult || p.bindsCalls() {
		v.callBindings = make(map[int]string)
	}
	if p.Shortened() {
		return v.renderShort(), &v, v.err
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
		if child.shared {
			continue
		}
		fmt.Fprintf(&b, "namespace %s\n%s\nend %s\n", ns, body, ns)
	}
	limit := "Nat"
	if v.signed {
		limit = "Int"
	}
	fmt.Fprintf(&b, "def indexLimit : %s := %d\n", limit, uint64(1)<<(p.Bits-1))
	b.WriteString(plan.tableDefs)
	if plan.goNames {
		if err := v.useGoNames(plan.earlyStep, plan.scope); err != nil {
			return "", nil, err
		}
	}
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
