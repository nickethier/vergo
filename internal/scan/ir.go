// Package scan represents read-only slice loops after induction-variable normalization.
package scan

type Program struct {
	Package, Function string
	Bits              int
	Inputs            []string // []uint64, uint64
	Result            string   // bool, int, uint64
	Entry, Step       *Node    // entry ends in next, return or panic. Step may be nil for a caller
	Callee            *Program `json:",omitempty"` // same-argument direct call
}

type Node struct {
	Kind    string // branch, next, return, panic
	Cond    *Expr  `json:",omitempty"`
	Yes, No *Node
	I, Acc  *Expr // next index, accumulator (nil defaults to zero)
	Value   *Expr // return expression
}
type Expr struct {
	Kind  string // i, acc, key, len, read, const, +, min, max, ==, !=, <, <=, >, >=, call
	Type  string // int, uint64, bool
	Arg   int    // len/read/key original argument number
	Value string // const decimal, -1, true or false
	X, Y  *Expr  // read index X, binary X/Y
}
