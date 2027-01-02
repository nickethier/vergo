package logic

import (
	"bytes"
	"fmt"
	"slices"
)

// Check the entire graph before dropping dead nodes. Forward references
// would also break the termination argument for the postorder walk.
func validateSpec(s Spec) error {
	if max(len(s.Inputs), len(s.Nodes), len(s.Assumptions), len(s.Dependencies)) > MaxItems {
		return fmt.Errorf("%w: list longer than %d", ErrLimit, MaxItems)
	}
	if s.Width != 32 && s.Width != 64 {
		return fmt.Errorf("invalid target width %d", s.Width)
	}
	for i, t := range s.Inputs {
		if t != Bool && t.Bits() == 0 {
			return fmt.Errorf("input %d: unknown sort %d", i, t)
		}
	}
	for i, n := range s.Nodes {
		if err := validateNode(s.Inputs, s.Nodes[:i], n); err != nil {
			return fmt.Errorf("node %d: %w", i, err)
		}
	}
	boolean := func(i uint32) bool {
		return i < uint32(len(s.Nodes)) && s.Nodes[i].Sort == Bool
	}
	for i, a := range s.Assumptions {
		if !boolean(a) {
			return fmt.Errorf("assumption %d: expected a Boolean node", i)
		}
	}
	if !boolean(s.Conclusion) {
		return fmt.Errorf("conclusion must reference a Boolean node")
	}
	return nil
}

func validateNode(inputs []Sort, earlier []Node, n Node) error {
	if len(n.Args) > 3 {
		return fmt.Errorf("too many operands")
	}
	var args [3]Sort
	for i, a := range n.Args {
		if a >= uint32(len(earlier)) {
			return fmt.Errorf("operand %d does not reference an earlier node", i)
		}
		args[i] = earlier[a].Sort
	}
	if n.Op != Arg && n.Op != Const && n.Value != 0 {
		return fmt.Errorf("unexpected value for opcode %d", n.Op)
	}
	var valid bool
	switch n.Op {
	case Arg:
		valid = len(n.Args) == 0 && n.Value < uint64(len(inputs)) && inputs[n.Value] == n.Sort
	case Const:
		valid = len(n.Args) == 0 && n.Sort.accepts(n.Value)
	case Add, Sub, Mul, BitAnd, BitOr, BitXor, BitClear, Lt, Le:
		result := args[0]
		if n.Op == Lt || n.Op == Le {
			result = Bool
		}
		valid = len(n.Args) == 2 && args[0].Bits() != 0 &&
			args[0] == args[1] && n.Sort == result
	case Convert:
		valid = len(n.Args) == 1 && args[0].Bits() != 0 && n.Sort.Bits() != 0
	case BitNot:
		valid = len(n.Args) == 1 && args[0].Bits() != 0 && n.Sort == args[0]
	case Shl, Shr:
		valid = len(n.Args) == 2 && args[0].Bits() != 0 && n.Sort == args[0] &&
			args[1].Bits() != 0 && !args[1].Signed()
	case And, Or:
		valid = len(n.Args) == 2 && args[0] == Bool && args[1] == Bool && n.Sort == Bool
	case Eq:
		valid = len(n.Args) == 2 && args[0] == args[1] && n.Sort == Bool
	case Not:
		valid = len(n.Args) == 1 && args[0] == Bool && n.Sort == Bool
	case Ite:
		valid = len(n.Args) == 3 && args[0] == Bool && args[1] == args[2] && n.Sort == args[1]
	default:
		return fmt.Errorf("unknown opcode %d", n.Op)
	}
	if !valid {
		return fmt.Errorf("invalid operands or result for opcode %d", n.Op)
	}
	return nil
}

func canonical(s Spec) (Spec, error) {
	if err := validateSpec(s); err != nil {
		return Spec{}, err
	}
	c := Spec{Width: s.Width, Inputs: slices.Clone(s.Inputs), Dependencies: slices.Clone(s.Dependencies)}
	slices.SortFunc(c.Dependencies, func(a, b ID) int { return bytes.Compare(a[:], b[:]) })
	for i := 1; i < len(c.Dependencies); i++ {
		if c.Dependencies[i] == c.Dependencies[i-1] {
			return Spec{}, fmt.Errorf("duplicate dependency %x", c.Dependencies[i])
		}
	}

	// The opcode fixes arity. Map each original index to one plus its
	// canonical index, reserving zero for nodes yet to be emitted.
	type key struct {
		op    Op
		sort  Sort
		value uint64
		args  [3]uint32
	}
	// Keep canonical operands in owned blocks. Each node
	// receives a capacity-limited slice so appending cannot alter a sibling.
	// Limit retained capacity when most of the input is unreachable.
	hint := min(len(s.Nodes), 2048)
	operands := make([]uint32, 0, 3*hint)
	c.Nodes = make([]Node, 0, hint)
	intern := make(map[key]uint32, len(s.Nodes))
	seen := make([]uint32, len(s.Nodes))
	stack := make([]uint32, 0, len(s.Nodes))
	visit := func(root uint32) uint32 {
		stack = append(stack, root)
	walk:
		for len(stack) > 0 {
			i := stack[len(stack)-1]
			if seen[i] == 0 {
				n := s.Nodes[i]
				k := key{op: n.Op, sort: n.Sort, value: n.Value}
				for j, a := range n.Args {
					if seen[a] == 0 {
						stack = append(stack, a)
						continue walk
					}
					k.args[j] = seen[a] - 1
				}
				id, ok := intern[k]
				if !ok {
					id = uint32(len(c.Nodes))
					intern[k] = id
					if len(n.Args) > 0 {
						start := len(operands)
						operands = append(operands, k.args[:len(n.Args)]...)
						n.Args = operands[start:len(operands):len(operands)]
					} else {
						n.Args = nil
					}
					c.Nodes = append(c.Nodes, n)
				}
				seen[i] = id + 1
			}
			stack = stack[:len(stack)-1]
		}
		return seen[root] - 1
	}
	for _, a := range s.Assumptions {
		c.Assumptions = append(c.Assumptions, visit(a))
	}
	c.Conclusion = visit(s.Conclusion)
	return c, nil
}
