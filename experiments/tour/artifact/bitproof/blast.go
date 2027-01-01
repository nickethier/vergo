package bitproof

import (
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
	"github.com/nickethier/vergo/experiments/tour/artifact/proofpath"
)

// Least significant bit first. The only primitive gates are AND and
// complement. Replay supplies proved applications instead of a solver.
type word []edge
type circuit struct {
	*work
	andGate func(pair) edge
}

func (c circuit) and(x, y edge) edge {
	if !c.charge() {
		return 0
	}
	p := ordered(x, y)
	if z, ok := p.trivial(); ok {
		return z
	}
	return c.andGate(p)
}
func (c circuit) or(x, y edge) edge  { return c.and(x^1, y^1) ^ 1 }
func (c circuit) xor(x, y edge) edge { return c.or(c.and(x, y^1), c.and(x^1, y)) }
func (c circuit) mux(b, x, y edge) edge {
	if x == y {
		return x
	}
	return c.or(c.and(b, x), c.and(b^1, y))
}

func (c circuit) add(x, y word, sub edge) word {
	out := make(word, len(x))
	// Two's-complement subtraction is x + complement(y) + 1.
	carry := sub
	for i, a := range x {
		b := y[i] ^ sub
		diff := c.xor(a, b)
		out[i] = c.xor(diff, carry)
		carry = c.or(c.and(a, b), c.and(diff, carry))
	}
	return out
}

func (c circuit) shift(x, y word, left, signed bool) word {
	// A barrel shifter. Stages beyond the width saturate to zero or
	// sign fill before any host-language shift could overflow.
	fill := edge(0)
	if !left && signed {
		fill = x[len(x)-1]
	}
	stride := 1
	for _, b := range y {
		if b != 0 {
			next := make(word, len(x))
			for i, v := range x {
				j := i + stride
				if left {
					j = i - stride
				}
				a := fill
				if j >= 0 && j < len(x) {
					a = x[j]
				}
				next[i] = c.mux(b, a, v)
			}
			x = next
		}
		stride = min(2*stride, len(x))
	}
	return x
}

func (c circuit) op(n logic.Node, source logic.Sort, x, y, z word) word {
	out := make(word, max(1, n.Sort.Bits()))
	switch n.Op {
	case logic.Const:
		for i := range out {
			out[i] = edge(n.Value >> i & 1)
		}
	case logic.Convert:
		copy(out, x)
		if source.Signed() {
			for i := len(x); i < len(out); i++ {
				out[i] = x[len(x)-1]
			}
		}
	case logic.Add:
		return c.add(x, y, 0)
	case logic.Sub:
		return c.add(x, y, 1)
	case logic.Mul:
		for i, b := range y {
			if b == 0 {
				continue
			}
			row := make(word, len(x))
			for j := i; j < len(row); j++ {
				row[j] = c.and(b, x[j-i])
			}
			out = c.add(out, row, 0)
			if c.err != nil {
				return nil
			}
		}
	case logic.Shl, logic.Shr:
		return c.shift(x, y, n.Op == logic.Shl, source.Signed())
	case logic.Eq:
		out[0] = 1
		for i, a := range x {
			out[0] = c.and(out[0], c.xor(a, y[i])^1)
		}
	case logic.Le, logic.Lt:
		// A more significant unequal bit overrides every lower bit. Flipping
		// both sign bits maps signed order to unsigned order.
		if n.Op == logic.Le {
			out[0] = 1
		}
		for i, a := range x {
			b := y[i]
			if source.Signed() && i == len(x)-1 {
				a ^= 1
				b ^= 1
			}
			out[0] = c.mux(c.xor(a, b), b, out[0])
		}
	default:
		for i := range out {
			switch n.Op {
			case logic.Not, logic.BitNot:
				out[i] = x[i] ^ 1
			case logic.And, logic.BitAnd:
				out[i] = c.and(x[i], y[i])
			case logic.Or, logic.BitOr:
				out[i] = c.or(x[i], y[i])
			case logic.BitXor:
				out[i] = c.xor(x[i], y[i])
			case logic.BitClear:
				out[i] = c.and(x[i], y[i]^1)
			case logic.Ite:
				out[i] = c.mux(x[0], y[i], z[i])
			default:
				c.err = proofpath.ErrUnsupported
				return nil
			}
		}
	}
	return out
}

// translate receives only a validated, canonical obligation. Dependencies
// are independent goals and never become assumptions here.
func (c circuit) translate(s logic.Spec, inputs []word) (edge, error) {
	words := make([]word, len(s.Nodes))
	for i, n := range s.Nodes {
		if !c.charge() {
			return 0, c.err
		}
		if n.Op == logic.Arg {
			words[i] = inputs[n.Value]
			continue
		}
		var args [3]word
		var source logic.Sort
		for j, k := range n.Args {
			args[j] = words[k]
			if j == 0 {
				source = s.Nodes[k].Sort
			}
		}
		words[i] = c.op(n, source, args[0], args[1], args[2])
		if c.err != nil {
			return 0, c.err
		}
	}
	result := words[s.Conclusion][0]
	for _, a := range s.Assumptions {
		result = c.or(words[a][0]^1, result)
	}
	if c.err != nil {
		return 0, c.err
	}
	return result, c.ctx.Err()
}
