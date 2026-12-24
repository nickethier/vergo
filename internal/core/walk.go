package core

import (
	"go/token"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// Charge expansion to the whole traversal, never to a fork's private state.
// The map decision tree has a tighter limit because it replays accesses.
type expansionWork int

func (w *expansionWork) charge(n, limit int) bool {
	if n > limit-int(*w) {
		return false
	}
	*w += expansionWork(n)
	return true
}

// walkBranch keeps checks and stores on the parent, visits successors in SSA
// order and gives each path a private environment. The false edge consumes
// the original state. Synthetic branches (e.g. a map presence test) follow
// the same convention, with edge 0 representing the true case.
func walkBranch[S any](n *Node, cond *Expr, state S, fork func(S) S, visit func(S, int) (*Node, error)) (*Node, error) {
	yes, err := visit(fork(state), 0)
	if err != nil {
		return nil, err
	}
	no, err := visit(state, 1)
	if err != nil {
		return nil, err
	}
	n.Kind, n.Cond, n.Yes, n.No = "branch", cond, yes, no
	return n, nil
}

func boolLiteral(b bool) *Expr { return &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(b)} }

type operandReader func(ssa.Value) *Expr

func (l *lowering) operands(env bindings) operandReader {
	return func(v ssa.Value) *Expr { return l.value(env, v) }
}

// Specialized paths restrict the admitted operations and account for their
// effects. Resolve operands and the concrete result type in one place.
func (l *lowering) binary(v *ssa.BinOp, read operandReader) *Expr {
	x, y := read(v.X), read(v.Y)
	if x == nil || y == nil {
		return nil
	}
	switch v.Op {
	case token.LSS, token.LEQ, token.GTR, token.GEQ, token.EQL, token.NEQ:
	case token.ADD, token.SUB, token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.AND_NOT, token.SHL, token.SHR:
	default:
		return nil
	}
	// Keep the historical argument-first shape of index search predicates.
	if v.Op == token.EQL && x.Op == "read" && y.Op == "arg" && len(l.p.Results) == 1 && l.p.Results[0] == "int" {
		x, y = y, x
	}
	op := v.Op.String()
	if float(x.Type) && l.typ(v.Type()) != "bool" {
		op = floatOps[v.Op]
	}
	return &Expr{Op: op, Type: l.typ(v.Type()), Args: []*Expr{x, y}}
}

// unary handles value operators after the caller resolves address operations.
func unary(v *ssa.UnOp, read operandReader) *Expr {
	x := read(v.X)
	if x == nil {
		return nil
	}
	switch {
	case v.Op == token.NOT && x.Type == "bool":
		return &Expr{Op: "!", Type: "bool", Args: []*Expr{x}}
	case v.Op == token.SUB && number(x.Type):
		zero := &Expr{Op: "const", Type: x.Type, Value: "0"}
		return &Expr{Op: "-", Type: x.Type, Args: []*Expr{zero, x}}
	case v.Op == token.SUB && float(x.Type):
		return &Expr{Op: "float-negate", Type: x.Type, Args: []*Expr{x}}
	case v.Op == token.XOR && number(x.Type):
		return &Expr{Op: "complement", Type: x.Type, Args: []*Expr{x}}
	}
	return nil
}
