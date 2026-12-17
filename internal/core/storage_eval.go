package core

import (
	"cmp"
	"strconv"
)

// Storage results expose the visible length and capacity via Slice. Word is
// zero for fresh allocation or the one-based argument number for a borrow.
// Fields[0].Word records the offset relative to that argument.
func evalStorage(p *Program, args []Value, limit *int, site *FaultSite) ([]Value, error) {
	bound := uint64(1) << (p.Bits - 1)
	fuel := uint64(1)
	for _, a := range args {
		if uint64(cap(a.Slice)) >= bound {
			return nil, ErrInvalid
		}
		fuel += uint64(len(a.Slice))
	}
	if limit != nil {
		fuel = uint64(*limit)
	}
	var state []Value
	var expr func(*Expr) (Value, error)
	expr = func(x *Expr) (Value, error) {
		var a [4]Value
		for i, c := range x.Args {
			v, err := expr(c)
			if err != nil {
				return Value{}, err
			}
			a[i] = v
		}
		u, v := a[0].Word, a[1].Word
		s, t := a[0].Slice, a[1].Slice
		var n uint64
		switch x.Op {
		case "arg":
			return Value{Word: uint64(x.ID + 1), Slice: args[x.ID].Slice, Fields: []Value{{}}}, nil
		case "slot":
			return state[x.ID], nil
		case "const":
			n, _ = strconv.ParseUint(x.Value, 10, 64)
		case "len":
			n = uint64(len(s))
		case "cap":
			n = uint64(cap(s))
		case "head":
			if len(s) == 0 {
				return Value{}, ErrBounds
			}
			n = s[0]
		case "+":
			n = narrow(u+v, x.Type, p.Bits)
		case "==", "!=", "<", ">":
			order := cmp.Compare(u, v)
			if x.Args[0].Type == "int" {
				order = cmp.Compare(int64(u), int64(v))
			}
			n = boolWord(x.Op == "==" && order == 0 || x.Op == "!=" && order != 0 ||
				x.Op == "<" && order < 0 || x.Op == ">" && order > 0)
		case "window":
			// Negative ints are sign-extended words above every valid capacity.
			h, m := a[2].Word, a[3].Word
			if v > h || h > m || m > uint64(cap(s)) {
				return Value{}, ErrBounds
			}
			return Value{Word: u, Slice: s[v:h:m], Fields: []Value{{Word: a[0].Fields[0].Word + v}}}, nil
		case "alloc":
			if u > v || v >= bound {
				return Value{}, ErrBounds
			}
			if v > 1<<24 {
				return Value{}, ErrInvalid
			}
			return Value{Slice: make([]uint64, u, v), Fields: []Value{{}}}, nil
		case "copied":
			n = uint64(min(len(s), len(t)))
		case "refresh":
			off := int(a[1].Fields[0].Word)
			if off > cap(s)-cap(t) {
				return Value{}, ErrInvalid
			}
			return Value{Slice: s[off : off+len(t) : off+cap(t)], Fields: a[1].Fields}, nil
		case "extend", "copyAt", "observe", "clearSpare":
			// Persistent updates keep SSA reads and overlapping copy sources stable.
			z := make([]uint64, len(s), cap(s))
			copy(z[:cap(z)], s[:cap(s)])
			if x.Op == "clearSpare" {
				clear(z[len(z) : len(z)+len(t)])
				return Value{Slice: z, Fields: a[0].Fields}, nil
			}
			if x.Op == "extend" {
				if uint64(len(s))+uint64(len(t)) >= bound {
					return Value{}, ErrRepresentation
				}
				if len(s)+len(t) > 1<<24 {
					return Value{}, ErrInvalid
				}
				z = append(z, t...)
				if len(z) <= cap(s) {
					return Value{Slice: z, Fields: a[0].Fields}, nil
				}
			} else {
				off := a[1].Fields[0].Word
				if x.Op == "observe" {
					if len(a[2].Slice) > cap(t) {
						return a[0], nil
					}
					t = t[:cap(t)]
				}
				if off+uint64(len(t)) > uint64(cap(z)) {
					return Value{}, ErrInvalid
				}
				copy(z[off:off+uint64(len(t))], a[2].Slice)
			}
			return Value{Slice: z, Fields: []Value{{}}}, nil
		}
		return Value{Word: n}, nil
	}
	var pos cursor
	for n := p.Entry; ; {
		for i, x := range n.Checks {
			if _, err := expr(x); err != nil {
				*site = pos.site(p, x.Op, i)
				return nil, err
			}
		}
		if n.Kind == "branch" {
			c, err := expr(n.Cond)
			if err != nil {
				return nil, err
			}
			if c.Word != 0 {
				pos.branch(true)
				n = n.Yes
			} else {
				pos.branch(false)
				n = n.No
			}
			continue
		}
		vs := make([]Value, len(n.Values))
		for i, x := range n.Values {
			v, err := expr(x)
			if err != nil {
				return nil, err
			}
			vs[i] = v
		}
		if n.Kind == "return" {
			return vs, nil
		}
		if fuel == 0 {
			*site = pos.site(p, "next", len(n.Checks))
			return nil, ErrFuel
		}
		fuel--
		pos.next()
		state = vs
		n = p.Step
	}
}
