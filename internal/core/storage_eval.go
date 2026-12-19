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
			return (sliceWindow{cells: args[x.ID].Slice, origin: uint64(x.ID + 1)}).value(), nil
		case "slot":
			return state[x.ID], nil
		case "const":
			if x.Type == "bool" {
				n = boolWord(x.Value == "true")
			} else {
				n, _ = strconv.ParseUint(x.Value, 10, 64)
			}
		case "len":
			n = uint64(len(s))
		case "cap":
			n = uint64(cap(s))
		case "head", "read":
			// The legacy head operation has an implicit zero index.
			word, err := storageViewOf(a[0]).read(v)
			if err != nil {
				return Value{}, err
			}
			n = word
		case "store":
			updated, err := storageViewOf(a[0]).store(v, a[2].Word)
			if err != nil {
				return Value{}, err
			}
			return updated.value(), nil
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
			view, err := storageViewOf(a[0]).sub(v, a[2].Word, a[3].Word)
			if err != nil {
				return Value{}, err
			}
			return view.value(), nil
		case "alloc":
			if u > v || v >= bound {
				return Value{}, ErrBounds
			}
			if v > 1<<24 {
				return Value{}, ErrInvalid
			}
			return (sliceWindow{cells: make([]uint64, u, v)}).value(), nil
		case "copied":
			n = uint64(min(len(s), len(t)))
		case "refresh":
			old := storageViewOf(a[1])
			view, err := storageViewOf(a[0]).sub(old.offset, old.offset+uint64(len(t)), old.offset+uint64(cap(t)))
			if err != nil {
				return Value{}, ErrInvalid
			}
			return view.value(), nil
		case "clearSpare":
			view := storageViewOf(a[0]).fork()
			clear(view.cells[len(s) : len(s)+len(t)])
			return view.value(), nil
		case "extend":
			if uint64(len(s))+uint64(len(t)) >= bound {
				return Value{}, ErrRepresentation
			}
			if len(s)+len(t) > 1<<24 {
				return Value{}, ErrInvalid
			}
			view := storageViewOf(a[0]).fork()
			view.cells = append(view.cells, t...)
			if len(view.cells) > cap(s) {
				view.offset = 0
			}
			return view.value(), nil
		case "copyAt", "observe":
			dst := storageViewOf(a[1])
			if x.Op == "observe" {
				if len(a[2].Slice) > cap(t) {
					return a[0], nil
				}
				dst.cells = t[:cap(t)]
			}
			root := storageViewOf(a[0]).fork()
			end := dst.offset + uint64(len(dst.cells))
			view, err := root.sub(dst.offset, end, end)
			if err != nil {
				return Value{}, ErrInvalid
			}
			copy(view.cells, a[2].Slice)
			return root.value(), nil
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
