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
		if (sort == Bool && inputs[i] > 1) || (sort == BV8 && inputs[i] > 255) {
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
		case Lt:
			values[i] = truth(values[a[0]] < values[a[1]])
		case Le:
			values[i] = truth(values[a[0]] <= values[a[1]])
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
		if n.Sort == BV8 {
			values[i] &= 255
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
