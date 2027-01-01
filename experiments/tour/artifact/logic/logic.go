// Package logic represents immutable scalar proof obligations. See
// docs/design/logical-verification.md for the v1 wire format and semantics.
package logic

import (
	"crypto/sha256"
	"errors"
)

type Sort uint8

const (
	Bool Sort = iota + 1
	BV8
	BV64
)

type Op uint8

const (
	Arg Op = iota + 1
	Const
	Add
	Sub
	Lt
	Le
	Eq
	Not
	Ite
)

const (
	LogicVersion     = 1
	SemanticsVersion = 1
	MaxItems         = 1 << 16 // per top-level list
	MaxBytes         = 4 << 20
)

var ErrLimit = errors.New("logic resource limit exceeded")

type ID [sha256.Size]byte

// Node references earlier nodes by index. Value holds the input index for
// Arg or the unsigned literal for Const. All other operations require zero.
type Node struct {
	Op    Op
	Sort  Sort
	Value uint64
	Args  []uint32
}

// Spec is mutable construction data. The versions are implicit in this API.
// Dependencies are required checks and never add hypotheses.
type Spec struct {
	Width        uint8
	Inputs       []Sort
	Nodes        []Node
	Assumptions  []uint32
	Conclusion   uint32
	Dependencies []ID
}

// Obligation can only be constructed by New or Decode.
type Obligation struct {
	spec Spec
	wire []byte
}

// ID identifies canonical content. Compare bytes before reusing artifacts.
func (o *Obligation) ID() ID        { return sha256.Sum256(o.wire) }
func (o *Obligation) Bytes() []byte { return append([]byte(nil), o.wire...) }

// Spec returns an independent copy in canonical order.
func (o *Obligation) Spec() Spec {
	s := o.spec
	s.Inputs = append([]Sort(nil), s.Inputs...)
	s.Nodes = append([]Node(nil), s.Nodes...)
	for i, n := range s.Nodes {
		s.Nodes[i].Args = append([]uint32(nil), n.Args...)
	}
	s.Assumptions = append([]uint32(nil), s.Assumptions...)
	s.Dependencies = append([]ID(nil), s.Dependencies...)
	return s
}

// New validates every node, then interns reachable expressions in v1 order.
func New(s Spec) (*Obligation, error) {
	c, err := canonical(s)
	if err != nil {
		return nil, err
	}
	return &Obligation{spec: c, wire: encode(c)}, nil
}
