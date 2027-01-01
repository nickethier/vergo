package logic

import "fmt"

// Eval evaluates the implication at one assignment, without checking
// dependencies. A true result does not establish a universal claim.
func (o *Obligation) Eval(inputs []uint64) (bool, error) {
	if o == nil || len(o.spec.Nodes) == 0 {
		return false, fmt.Errorf("uninitialized obligation")
	}
	s := &o.spec
	if len(inputs) != len(s.Inputs) {
		return false, fmt.Errorf("got %d inputs, want %d", len(inputs), len(s.Inputs))
	}
	for i, sort := range s.Inputs {
		if !sort.accepts(inputs[i]) {
			return false, fmt.Errorf("input %d out of range", i)
		}
	}

	// All operators are total. Evaluate each shared expression once in
	// topological order, including both arms of a conditional.
	values := make([]uint64, len(s.Nodes))
	for i, n := range s.Nodes {
		a := n.Args
		switch n.Op {
		case Arg:
			values[i] = inputs[n.Value]
		case Const:
			values[i] = n.Value
		case Add:
			values[i] = values[a[0]] + values[a[1]]
		case Sub:
			values[i] = values[a[0]] - values[a[1]]
		case Mul:
			values[i] = values[a[0]] * values[a[1]]
		case BitAnd, And:
			values[i] = values[a[0]] & values[a[1]]
		case BitOr, Or:
			values[i] = values[a[0]] | values[a[1]]
		case BitXor:
			values[i] = values[a[0]] ^ values[a[1]]
		case BitClear:
			values[i] = values[a[0]] &^ values[a[1]]
		case BitNot:
			values[i] = ^values[a[0]]
		case Shl:
			values[i] = values[a[0]] << values[a[1]]
		case Shr:
			x, y := values[a[0]], values[a[1]]
			if n.Sort.Signed() {
				values[i] = uint64(signExtend(x, n.Sort) >> y)
			} else {
				values[i] = x >> y
			}
		case Convert:
			src := s.Nodes[a[0]].Sort
			values[i] = values[a[0]]
			if src.Signed() {
				values[i] = uint64(signExtend(values[i], src))
			}
		case Lt, Le:
			t := s.Nodes[a[0]].Sort
			x, y := values[a[0]], values[a[1]]
			less := x < y
			if t.Signed() {
				less = signExtend(x, t) < signExtend(y, t)
			}
			values[i] = truth(less || n.Op == Le && x == y)
		case Eq:
			values[i] = truth(values[a[0]] == values[a[1]])
		case Not:
			values[i] = truth(values[a[0]] == 0)
		case Ite:
			if values[a[0]] == 1 {
				values[i] = values[a[1]]
			} else {
				values[i] = values[a[2]]
			}
		default:
			return false, fmt.Errorf("cannot evaluate opcode %d", n.Op)
		}
		if bits := n.Sort.Bits(); bits != 0 && bits < 64 {
			values[i] &= (uint64(1) << bits) - 1
		}
	}
	for _, a := range s.Assumptions {
		if values[a] == 0 {
			return true, nil
		}
	}
	return values[s.Conclusion] == 1, nil
}

func truth(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func signExtend(v uint64, t Sort) int64 {
	shift := 64 - t.Bits()
	return int64(v<<shift) >> shift
}
