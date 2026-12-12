package scan

import (
	"cmp"
	"errors"
	"strconv"
)

var (
	ErrPanic   = errors.New("explicit panic")
	ErrInvalid = errors.New("invalid scan operation")
	ErrFuel    = errors.New("scan exhausted len+1 visits")
)

// Eval interprets the validated IR. The result word encodes bool as 0 or 1,
// uint64 unchanged and int sign-extended to 64 bits (decode with int64).
// Only the inputs named by p.Inputs are observed.
func Eval(p *Program, xs, ys []uint64, key uint64) (uint64, error) {
	if err := Validate(p); err != nil {
		return 0, err
	}
	s := frame{args: [2][]uint64{xs, ys}, key: key, limit: uint64(1) << (p.Bits - 1)}
	for i, typ := range p.Inputs {
		if typ == "[]uint64" && uint64(len(s.args[i])) >= s.limit {
			return 0, ErrInvalid
		}
	}
	return s.run(p)
}

type frame struct {
	args       [2][]uint64
	key, limit uint64
	i, acc     uint64
	callee     *Program
}

func (s frame) run(p *Program) (uint64, error) {
	s.callee = p.Callee
	s.i, s.acc = 0, 0
	fuel := uint64(len(s.args[0])) + 1
	n := p.Entry
	for {
		switch n.Kind {
		case "branch":
			cond, err := s.eval(n.Cond)
			if err != nil {
				return 0, err
			}
			if cond != 0 {
				n = n.Yes
			} else {
				n = n.No
			}
		case "return":
			return s.eval(n.Value)
		case "panic":
			return 0, ErrPanic
		case "next":
			// Both expressions refer to the pre-transition frame.
			i, err := s.eval(n.I)
			if err != nil {
				return 0, err
			}
			var acc uint64
			if n.Acc != nil {
				acc, err = s.eval(n.Acc)
				if err != nil {
					return 0, err
				}
			}
			if fuel == 0 {
				return 0, ErrFuel
			}
			fuel--
			s.i, s.acc = i, acc
			n = p.Step
		default:
			return 0, ErrInvalid
		}
	}
}

func (s *frame) eval(e *Expr) (uint64, error) {
	switch e.Kind {
	case "i":
		return s.i, nil
	case "acc":
		return s.acc, nil
	case "key":
		return s.key, nil
	case "call":
		return s.run(s.callee)
	case "len":
		return uint64(len(s.args[e.Arg])), nil
	case "const":
		switch e.Value {
		case "true":
			return 1, nil
		case "false":
			return 0, nil
		case "-1":
			return ^uint64(0), nil
		}
		return strconv.ParseUint(e.Value, 10, 64)
	}
	x, err := s.eval(e.X)
	if err != nil {
		return 0, err
	}
	if e.Kind == "read" {
		xs := s.args[e.Arg]
		if x >= uint64(len(xs)) {
			return 0, ErrInvalid
		}
		return xs[x], nil
	}
	y, err := s.eval(e.Y)
	if err != nil {
		return 0, err
	}
	switch e.Kind {
	case "+":
		if x >= s.limit || y >= s.limit-x {
			return 0, ErrInvalid
		}
		return x + y, nil
	case "min":
		return min(x, y), nil
	case "max":
		return max(x, y), nil
	}
	order := cmp.Compare(x, y)
	if e.X.Type == "int" {
		order = cmp.Compare(int64(x), int64(y))
	}
	var yes bool
	switch e.Kind {
	case "==":
		yes = order == 0
	case "!=":
		yes = order != 0
	case "<":
		yes = order < 0
	case ">":
		yes = order > 0
	case "<=":
		yes = order <= 0
	case ">=":
		yes = order >= 0
	default:
		return 0, ErrInvalid
	}
	if yes {
		return 1, nil
	}
	return 0, nil
}
