// Package transition defines typed loop headers, pure expressions and
// simultaneous back-edge assignments shared by byte and index loops.
package transition

type Program struct {
	Version           int
	Package, Function string
	Bits              int // target Go int width
	Inputs            []string
	Result            string
	Slots             []Slot
	Step              *Node
}
type Slot struct {
	Type string
	Init *Expr
}
type Expr struct {
	Kind, Type, Value, Pos string
	Index                  int // zero-based for "slot" and "arg"
	X, Y                   *Expr
}

// Kinds: slot,arg,const(decimal),len (X slice),read(X slice,Y index),
// + - / and comparisons (< <= > >= == !=). Types uint8, int, bool, []uint64, uint64.
// Arithmetic wraps for uint8; int is guarded nonnegative as in internal/loop.
type Node struct {
	Kind    string // branch, next or return
	Cond    *Expr
	Yes, No *Node
	Values  []*Expr // simultaneous assignment or singleton return
}
