// Package ir defines Vergo's v1 acyclic, single-result scalar SSA.
package ir

const Version = 1

// Types are "uint64" or "bool". IDs are nonnegative. Inputs occupy IDs
// 0..len(Inputs)-1. Block IDs are slice indices, entry is 0.
// Pos is file:line:column or the closest source position available.
type Program struct {
	Version                   int
	Package, Function, Result string
	Inputs                    []string
	Blocks                    []Block
}
type Block struct {
	Params []Param
	Ops    []Op
	Term   Term
}
type Param struct {
	ID   int
	Type string
}

// Kinds: const (Value in decimal or true/false), + - * / %,
// == != < <= > >= and unary !. Args are value IDs.
type Op struct {
	ID                     int
	Type, Kind, Value, Pos string
	Args                   []int
}

// Kinds: return, if, jump. Value is the result or condition ID (0 for jump).
// Edges in true, false order.
type Term struct {
	Kind, Pos string
	Value     int
	Edges     []Edge
}
type Edge struct {
	Target int
	Args   []int
}
