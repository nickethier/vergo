package core

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Go compares two errors by their types and then by the values that they hold. It
// panics if both have one type whose values cannot be compared, such as a slice of
// messages, and a NaN is not equal to itself. So err == err can panic or be false,
// so the default model requires a known operand.
//
// It is enough to know one of the two errors on a path. This one is then
//
//   - nil or a package variable, which the Kind of the other one tells,
//   - a value of a basic type, which is equal to one of the same type and value,
//   - or an error that this rule has made with errors.New or fmt.Errorf. Its pointer
//     is equal to no other, so the model gives it a Kind of its own.
//
// When neither is known, a second attempt uses identities for outside errors
// under the comparable_errors assumption. See error_identities.go.

const (
	// The Kinds for errors that a rule makes are below otherKind. They are not
	// listed, so to all other code such an error is one of an unlisted type.
	maxMadeErrors = 16

	unknownErrors = "comparison of two errors, of which neither is a known package variable, nil or an error that the rule makes. == panics if both hold a slice, a map or a function"
)

// madeKind is the Kind of the ith error that the rule makes.
func madeKind(i int) int { return otherKind - 1 - i }

// makesNew reports whether v is an error that a call in its function makes.
func makesNew(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && (standardCall(c, "errors", "New") || errorConstructor(c.Call.StaticCallee()))
}

// askEqual notes what a comparison of x with an error that is no known variable
// needs. Root is the function under proof.
func (q *errorQuestions) askEqual(g *graph, x ssa.Value, hold func(types.Type)) {
	switch v := x.(type) {
	case *ssa.MakeInterface:
		if t := v.X.Type(); comparableBasic(t) {
			hold(t)
		}
	case *ssa.Call:
		// The call runs once, because the root of a rule runs once and the call is in
		// no loop. The errors that a rule gets, and those from code outside, can have
		// every Kind, so the model also covers one that comes back from there.
		if !g.rule || v.Parent() != q.root || !makesNew(v) || inCycle(v.Block()) || len(q.made) == maxMadeErrors {
			return
		}
		for _, c := range q.made {
			if c == v {
				return
			}
		}
		q.made = append(q.made, v)
	}
}

// comparableBasic reports whether t is a type of numbers, Booleans or strings in
// which each value is equal to itself.
func comparableBasic(t types.Type) bool {
	if _, param := types.Unalias(t).(*types.TypeParam); param {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean|types.IsString) != 0 && !holdsFloat(t)
}

// inCycle reports whether b can run twice in one call.
func inCycle(b *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{}
	var reach func(*ssa.BasicBlock) bool
	reach = func(from *ssa.BasicBlock) bool {
		for _, s := range from.Succs {
			if s == b {
				return true
			}
			if !seen[s] {
				seen[s] = true
				if reach(s) {
					return true
				}
			}
		}
		return false
	}
	return reach(b)
}

// markMade gives e, the model of what call c returns, the Kind of an error that
// the rule makes.
func (l *lowering) markMade(c *ssa.Call, e *Expr) {
	if e == nil || e.Type != errorRecord || !l.answers() {
		return
	}
	for i, made := range l.variants.errors.made {
		if made == c {
			e.Args[variantKind] = kindLiteral(madeKind(i))
		}
	}
}

// pathKind returns the Kind that the path knows error x to have.
func (l *lowering) pathKind(x *Expr) (int, bool) {
	if kind := l.field(x, variantKind); kind.Op == "const" {
		return constantKind(kind), true
	}
	for n := range 1 + len(l.p.Records[x.Type].Types) {
		if is, known := l.knownKind(x, n); known && is {
			return n, true
		}
	}
	return 0, false
}

// comparedErrors returns the operands of a comparison of two errors if neither is
// a package variable by its name.
func (l *lowering) comparedErrors(env bindings, inst ssa.Instruction) (v *ssa.BinOp, x, y *Expr) {
	v, ok := inst.(*ssa.BinOp)
	if !ok || v.Op != token.EQL && v.Op != token.NEQ || !isError(v.X.Type()) || !isError(v.Y.Type()) || nilConstant(v.X) || nilConstant(v.Y) ||
		l.codeTest(env, v) != nil || l.errorVariable(v.X) != nil || l.errorVariable(v.Y) != nil {
		return nil, nil, nil
	}
	x, y = l.value(env, v.X), l.value(env, v.Y)
	if x == nil || y == nil || x.Type != errorRecord || y.Type != errorRecord {
		return nil, nil, nil
	}
	return v, x, y
}

// holdsValue reports whether Kind n is one of a listed type.
func (l *lowering) holdsValue(n int) bool {
	return n > l.variants.kindsBefore(errorRecord) && n <= len(l.p.Records[errorRecord].Types)
}

// splitEqual splits the path at a comparison with a value of a known type, until
// it knows whether the other error has that type too.
func (l *lowering) splitEqual(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	v, x, y := l.comparedErrors(env, b.Instrs[j])
	if v == nil {
		return nil, nil
	}
	n, known := l.pathKind(x)
	if !known {
		x, y = y, x
		n, known = l.pathKind(x)
	}
	if !known && l.p.Records[errorRecord].Identity != 0 {
		// First separate nil and each package variable. For all remaining
		// values equality is equality of the two input identities.
		for k := range 1 + len(l.variants.errors.vars) {
			for _, operand := range []*Expr{x, y} {
				if _, ok := l.knownKind(operand, k); !ok {
					kind := l.field(operand, variantKind)
					test := kindTest(kind, k)
					if _, _, ok := kindFact(test); !ok {
						return nil, nil
					}
					return l.split(test, b, j, env, checks, stores)
				}
			}
		}
	}
	if !known || !l.holdsValue(n) {
		return nil, nil
	}
	if _, known := l.knownKind(y, n); known {
		return nil, nil
	}
	return l.split(kindTest(l.field(y, variantKind), n), b, j, env, checks, stores)
}

// equalErrors is the model of x == y for two errors, or nil if it has none.
func (l *lowering) equalErrors(x, y *Expr) *Expr {
	n, known := l.pathKind(x)
	m, knownToo := l.pathKind(y)
	if !known || n == otherKind {
		x, y, n, m, known, knownToo = y, x, m, n, knownToo, known
	}
	if !known || n == otherKind {
		if i := l.p.Records[errorRecord].Identity; i != 0 {
			for k := range 1 + len(l.variants.errors.vars) {
				for _, operand := range []*Expr{x, y} {
					if is, ok := l.knownKind(operand, k); !ok || is {
						return nil
					}
				}
			}
			return &Expr{Op: "==", Type: "bool", Args: []*Expr{l.field(x, i), l.field(y, i)}}
		}
		return nil
	}
	if l.holdsValue(n) {
		if is, known := l.knownKind(y, n); !known {
			return nil // splitEqual has asked.
		} else if !is {
			return boolLiteral(false)
		}
		held := l.variants.types[errorRecord][n-1-l.variants.kindsBefore(errorRecord)]
		a, b := l.held(x, n), l.held(y, n)
		if !comparableBasic(held) || a == nil || b == nil || a.Type != b.Type {
			return nil
		}
		return &Expr{Op: "==", Type: "bool", Args: []*Expr{a, b}}
	}
	if n != 0 && n <= l.variants.kindsBefore(errorRecord) {
		l.readsConstants(l.variants.errors.vars[n-1])
	}
	if knownToo {
		return boolLiteral(n == m)
	}
	return kindTest(l.field(y, variantKind), n)
}
