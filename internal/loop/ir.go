// Package loop models one natural loop with an acyclic body and two int
// header parameters. Each step either returns, fails or feeds the next pair.
package loop

// Index arithmetic uses Nat with explicit guards for the nonnegative Go int domain.
type Program struct {
	Version           int
	Package, Function string
	Bits              int
	Init              [2]*Expr
	Step              *Node
	// MissMinusOne decodes a normalized length result as Go int(-1).
	MissMinusOne bool    `json:",omitempty"`
	Helper       *Helper `json:",omitempty"`
}

// Helper is a same-package leaf called with the current index pair.
// Body uses lo and hi as its first and second formal parameters.
type Helper struct {
	Name string
	Body *Expr
}

// Expr kinds: lo, hi (header phi slots normalized to zero, length order), len, key, const
// (decimal nonnegative int or uint64 literal in Value), read (index X), midpoint (X lo, Y hi),
// + - / (int arithmetic, denominator must be positive constant), and
// < <= > >= == != (same type operands). Types: int, uint64, bool.
// Inputs are always ([]uint64, uint64). Read is only from the first argument.
type Expr struct {
	Kind, Type, Value, Pos string
	X, Y                   *Expr
}

// Branch has Cond and Yes/No. Return has A. Next has A,B in phi order.
// Trees only contain pure expressions. Reject dead/reordered partial ops.
type Node struct {
	Kind       string // "branch", "return", "next"
	Cond, A, B *Expr
	Yes, No    *Node
}
