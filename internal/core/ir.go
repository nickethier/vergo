// Package core is Vergo's typed, structured SSA representation.
package core

// Types are bool, uint8, uint64, int, uint and []uint64.
type Program struct {
	Version                int
	Package, Function      string
	Bits                   int
	Inputs, Results, Slots []string
	Entry, Step            *Node      // Step absent for acyclic code
	Callees                []*Program `json:",omitempty"` // nonrecursive; stable IDs by first use
}
type Node struct {
	Kind    string  // branch, return, next (simultaneous), panic
	Checks  []*Expr `json:",omitempty"` // partial operations evaluated in this block, in source order
	Cond    *Expr   `json:",omitempty"`
	Yes, No *Node   `json:",omitempty"`
	Values  []*Expr `json:",omitempty"`
}
type Expr struct {
	Op, Type string  // arg, slot, const, len, read, call, convert, min/max, !, or Go binary token
	ID       int     `json:",omitempty"` // arg/slot/callee index
	Value    string  `json:",omitempty"` // decimal or true/false
	Args     []*Expr `json:",omitempty"` // len(slice), read(slice,index), etc
}
