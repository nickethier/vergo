package core

import (
	"fmt"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A constructor can return nil with an error. The model returns a zero struct
// for the nil, which says nothing about a caller that follows the pointer. So
// each nil must come with a non-nil error, and a caller can use the pointer only
// where it has found that error to be nil. Both are facts about a path. The
// frontend checks them on SSA, and Validate checks them again on the IR.

const (
	NilResultsAssumptionKey = "nil_results"
	NilResultsAssumption    = "When the error result is nil, each pointer result is non-nil. When the error is non-nil, a pointer can be nil. The model then returns a zero struct, so a contract cannot tell nil from a pointer to a zero struct. A non-nil pointer points to a new struct that nothing else can reach, and the model does not describe its address. A slice in the struct can share memory with an argument or with another result. Allocation succeeds."
)

// errorFact says that a path has compared an error with nil.
type errorFact struct {
	flag   *Expr
	nonNil bool
}

// learn adds what one side of a branch says about an error.
func learn(facts []errorFact, cond *Expr, yes bool) []errorFact {
	for c, is := cond, yes; c != nil; c, is = c.Args[0], !is {
		if _, _, ok := kindFact(c); ok {
			return append(slices.Clip(facts), errorFact{c, is})
		}
		if c.Op != "!" || len(c.Args) != 1 {
			break
		}
	}
	if cond == nil || cond.Op != "!=" && cond.Op != "==" || len(cond.Args) != 2 {
		return facts
	}
	flag, null := cond.Args[0], cond.Args[1]
	if noError(flag) {
		flag, null = null, flag
	}
	if flag == nil || flag.Type != errorFlag || flag.Op == "const" || !noError(null) {
		return facts
	}
	return append(slices.Clip(facts), errorFact{flag, yes == (cond.Op == "!=")})
}

func noError(e *Expr) bool {
	return e != nil && e.Op == "const" && e.Type == errorFlag && e.Value == "false"
}

// hasError reports whether a path knows that an error is nonNil, or that it is
// nil.
func hasError(facts []errorFact, flag *Expr, nonNil bool) bool {
	if flag != nil && flag.Type == errorRecord {
		return knownError(facts, flag, nonNil)
	}
	if flag != nil && flag.Op == "const" && flag.Type == errorFlag {
		return flag.Value == "true" == nonNil
	}
	return slices.ContainsFunc(facts, func(f errorFact) bool { return f.nonNil == nonNil && reflect.DeepEqual(f.flag, flag) })
}

// knownError is hasError for an error with answers, whose Kind is 0 if it is nil.
func knownError(facts []errorFact, err *Expr, nonNil bool) bool {
	kind := &Expr{Op: "field", Type: "uint8", ID: variantKind, Args: []*Expr{err}}
	if err.Op == "struct" && len(err.Args) != 0 {
		kind = err.Args[variantKind]
	}
	if kind.Op == "const" {
		return kind.Value != "0" == nonNil
	}
	return slices.ContainsFunc(facts, func(f errorFact) bool {
		k, n, ok := kindFact(f.flag)
		if !ok || !reflect.DeepEqual(k, kind) {
			return false
		}
		if n == "0" {
			return f.nonNil != nonNil
		}
		return nonNil && f.nonNil // It is one of the listed errors.
	})
}

// callError returns the error that goes with the results of call.
func callError(q *Program, call *Expr) *Expr {
	return callResult(call, q.Results[len(q.Results)-1], len(q.Results)-1)
}

// nilWith returns the error that tells whether v, a pointer that a call
// returned, is nil. It returns nil if v cannot be nil.
func (l *lowering) nilWith(env bindings, v ssa.Value) *Expr {
	x, ok := v.(*ssa.Extract)
	if !ok || l.structs[x] == 0 {
		return nil
	}
	call := env[x.Tuple]
	if call == nil || call.Op != "call" {
		return nil
	}
	if q := l.p.callee(call.ID); slices.Contains(q.NilResults, x.Index) {
		return callError(q, call)
	}
	return nil
}

// checkNilUse rejects an instruction that needs a pointer to be non-nil on a
// path that has not checked the error.
func (l *lowering) checkNilUse(env bindings, inst ssa.Instruction) error {
	if _, ok := inst.(*ssa.Return); ok || l.structs == nil {
		return nil // checkNilReturn
	}
	for _, v := range inst.Operands(nil) {
		if err := l.nilWith(env, *v); err != nil && !hasError(l.facts, err, false) {
			return l.fail(inst, "pointer to a new struct used where its error may be non-nil")
		}
	}
	return nil
}

// checkNilReturn checks that each pointer in ret is non-nil unless the error in
// ret is non-nil.
func (l *lowering) checkNilReturn(env bindings, ret *ssa.Return) error {
	for _, i := range l.p.NewResults {
		var with *Expr
		if _, null := ret.Results[i].(*ssa.Const); !null {
			with = l.nilWith(env, ret.Results[i])
			if with == nil || hasError(l.facts, with, false) {
				continue
			}
		}
		if slices.Contains(l.p.NilResults, i) {
			err := l.value(env, ret.Results[len(ret.Results)-1])
			if err != nil && (hasError(l.facts, err, true) || with != nil && reflect.DeepEqual(err, with)) {
				continue
			}
		}
		return l.fail(ret, "pointer that may be nil returned without an error")
	}
	return nil
}

func (p *Program) validateNilResults() error {
	previous := -1
	for _, i := range p.NilResults {
		if i <= previous || !slices.Contains(p.NewResults, i) {
			return fmt.Errorf("invalid nil result %d", i)
		}
		previous = i
	}
	if last := p.Results[len(p.Results)-1]; len(p.NilResults) != 0 && last != errorFlag && last != errorRecord {
		return fmt.Errorf("nil results without an error")
	}
	return nil
}

// returnsNil reports whether result i of n can stand for a nil pointer.
func (b *bodyValidator) returnsNil(n *Node, i int) bool {
	return slices.Contains(b.p.NilResults, i) && b.zero(n.Values[i]) && hasError(b.facts, n.Values[len(n.Values)-1], true)
}

// mayBeNil returns the error that tells whether e, a result of a call, is nil.
func (b *bodyValidator) mayBeNil(e *Expr) *Expr {
	if e.Op != "extract" || len(e.Args) != 1 || e.Args[0].Op != "call" {
		return nil
	}
	if q := b.p.callee(e.Args[0].ID); slices.Contains(q.NilResults, e.ID) {
		return callError(q, e.Args[0])
	}
	return nil
}

// checkNilUses rejects a node that reads a struct whose pointer may be nil. The
// log can name such a struct when a call returns it, and a return can pass it on
// with the error.
func (b *bodyValidator) checkNilUses(n *Node, depth int) error {
	if !slices.ContainsFunc(b.p.Callees, func(q *Program) bool { return len(q.NilResults) != 0 }) {
		return nil
	}
	seen := map[*Expr]bool{}
	var visit func(*Expr, int) error
	visit = func(e *Expr, d int) error {
		if e == nil || seen[e] {
			return nil
		}
		seen[e] = true
		if err := b.charge(1, d); err != nil {
			return err
		}
		if err := b.mayBeNil(e); err != nil && !hasError(b.facts, err, false) {
			return fmt.Errorf("a struct is used where its error may be non-nil")
		}
		for _, a := range e.Args {
			if err := visit(a, d+1); err != nil {
				return err
			}
		}
		return nil
	}
	for _, e := range slices.Concat(n.Checks, []*Expr{n.Cond}) {
		if err := visit(e, depth); err != nil {
			return err
		}
	}
	for _, s := range n.ReceiverStores {
		if s.Value != nil && b.mayBeNil(s.Value) != nil && !s.Call && len(s.Path) == 0 {
			continue
		}
		if err := visit(s.Value, depth); err != nil {
			return err
		}
	}
	for i, e := range n.Values {
		if n.Kind == "return" && slices.Contains(b.p.NilResults, i) {
			err, with := n.Values[len(n.Values)-1], b.mayBeNil(e)
			if with != nil && (hasError(b.facts, err, true) || reflect.DeepEqual(err, with)) {
				continue
			}
		}
		if err := visit(e, depth); err != nil {
			return err
		}
	}
	return nil
}
