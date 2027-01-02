package logic

import (
	"bytes"
	"encoding/binary"
	"fmt"
	"io"
)

const domain = "vergo.obligation\x00"

// Choose the smallest language that represents the canonical DAG. Dead
// operations cannot change identity, but even unused inputs are quantified.
func versions(s Spec) (uint32, uint32) {
	for _, t := range s.Inputs {
		if t > BV64 {
			return ExtendedVersion, ExtendedVersion
		}
	}
	for _, n := range s.Nodes {
		if n.Sort > BV64 || n.Op > Ite {
			return ExtendedVersion, ExtendedVersion
		}
	}
	return LogicVersion, SemanticsVersion
}

// encode takes a canonical spec. Even with every list at MaxItems, the
// largest node (ite) uses 14 bytes and the entire encoding fits MaxBytes.
func encode(s Spec) []byte {
	// Reserve at most fourteen bytes per node (ite).
	b := make([]byte, 0, len(domain)+29+len(s.Inputs)+14*len(s.Nodes)+4*len(s.Assumptions)+len(ID{})*len(s.Dependencies))
	b = append(b, domain...)
	put := func(n uint32) { b = binary.BigEndian.AppendUint32(b, n) }
	logic, semantics := versions(s)
	put(logic)
	put(semantics)
	b = append(b, s.Width)
	put(uint32(len(s.Inputs)))
	for _, t := range s.Inputs {
		b = append(b, byte(t))
	}
	put(uint32(len(s.Nodes)))
	for _, n := range s.Nodes {
		b = append(b, byte(n.Op), byte(n.Sort))
		switch n.Op {
		case Arg:
			put(uint32(n.Value))
		case Const:
			switch n.Sort.Bits() {
			case 64:
				b = binary.BigEndian.AppendUint64(b, n.Value)
			case 32:
				b = binary.BigEndian.AppendUint32(b, uint32(n.Value))
			case 16:
				b = binary.BigEndian.AppendUint16(b, uint16(n.Value))
			default:
				b = append(b, byte(n.Value)) // Bool or byte
			}
		default:
			for _, a := range n.Args {
				put(a)
			}
		}
	}
	put(uint32(len(s.Assumptions)))
	for _, a := range s.Assumptions {
		put(a)
	}
	put(s.Conclusion)
	put(uint32(len(s.Dependencies)))
	for _, id := range s.Dependencies {
		b = append(b, id[:]...)
	}
	return b
}

type decoder struct {
	rest []byte
	err  error
}

func (d *decoder) uint32() uint32 {
	if d.err != nil {
		return 0
	}
	if len(d.rest) < 4 {
		d.err = io.ErrUnexpectedEOF
		return 0
	}
	n := binary.BigEndian.Uint32(d.rest)
	d.rest = d.rest[4:]
	return n
}

// Require enough remaining bytes for at least the smallest possible entry
// before allocating. Check the limit before converting the count to int.
func (d *decoder) count(minSize int) int {
	n := d.uint32()
	if n > MaxItems {
		d.err = fmt.Errorf("%w: list count %d", ErrLimit, n)
		return 0
	}
	if int(n) > len(d.rest)/minSize {
		d.err = io.ErrUnexpectedEOF
		return 0
	}
	return int(n)
}

func (d *decoder) node() (Node, error) {
	if len(d.rest) < 3 {
		return Node{}, io.ErrUnexpectedEOF
	}
	n := Node{Op: Op(d.rest[0]), Sort: Sort(d.rest[1])}
	d.rest = d.rest[2:]
	var arity int
	switch n.Op {
	case Arg:
		n.Value = uint64(d.uint32())
	case Const:
		switch n.Sort {
		case Bool, BV8, I8:
			n.Value = uint64(d.rest[0])
			d.rest = d.rest[1:]
		case BV16, I16:
			if len(d.rest) < 2 {
				return Node{}, io.ErrUnexpectedEOF
			}
			n.Value = uint64(binary.BigEndian.Uint16(d.rest))
			d.rest = d.rest[2:]
		case BV32, I32:
			n.Value = uint64(d.uint32())
		case BV64, I64:
			if len(d.rest) < 8 {
				return Node{}, io.ErrUnexpectedEOF
			}
			n.Value = binary.BigEndian.Uint64(d.rest)
			d.rest = d.rest[8:]
		default:
			return Node{}, fmt.Errorf("unknown literal sort %d", n.Sort)
		}
	case Not, BitNot, Convert:
		arity = 1
	case Add, Sub, Lt, Le, Eq, Mul, BitAnd, BitOr, BitXor, BitClear, Shl, Shr, And, Or:
		arity = 2
	case Ite:
		arity = 3
	default:
		return Node{}, fmt.Errorf("unknown opcode %d", n.Op)
	}
	if arity > 0 {
		n.Args = make([]uint32, arity)
		for i := range n.Args {
			n.Args[i] = d.uint32()
		}
	}
	return n, d.err
}

// Decode accepts only the unique versioned representation of a valid obligation.
// The returned obligation does not retain any reference to wire.
func Decode(wire []byte) (*Obligation, error) {
	if len(wire) > MaxBytes {
		return nil, fmt.Errorf("%w: wire size %d", ErrLimit, len(wire))
	}
	rest, ok := bytes.CutPrefix(wire, []byte(domain))
	if !ok {
		return nil, fmt.Errorf("invalid obligation prefix")
	}
	if len(rest) < 9 {
		return nil, io.ErrUnexpectedEOF
	}
	d := decoder{rest: rest}
	logic, semantics := d.uint32(), d.uint32()
	if (logic != LogicVersion || semantics != SemanticsVersion) &&
		(logic != ExtendedVersion || semantics != ExtendedVersion) {
		return nil, fmt.Errorf("unsupported obligation version")
	}
	s := Spec{Width: d.rest[0]}
	d.rest = d.rest[1:]
	s.Inputs = make([]Sort, d.count(1))
	for i := range s.Inputs {
		s.Inputs[i] = Sort(d.rest[i])
	}
	d.rest = d.rest[len(s.Inputs):]
	s.Nodes = make([]Node, d.count(3))
	for i := range s.Nodes {
		n, err := d.node()
		if err != nil {
			return nil, fmt.Errorf("node %d: %w", i, err)
		}
		s.Nodes[i] = n
	}
	s.Assumptions = make([]uint32, d.count(4))
	for i := range s.Assumptions {
		s.Assumptions[i] = d.uint32()
	}
	s.Conclusion = d.uint32()
	s.Dependencies = make([]ID, d.count(len(ID{})))
	if d.err != nil {
		return nil, d.err
	}
	for i := range s.Dependencies {
		s.Dependencies[i] = ID(d.rest[:len(ID{})])
		d.rest = d.rest[len(ID{}):]
	}
	if len(d.rest) != 0 {
		return nil, fmt.Errorf("trailing obligation bytes")
	}
	o, err := New(s)
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(wire, o.wire) {
		return nil, fmt.Errorf("noncanonical obligation")
	}
	return o, nil
}
