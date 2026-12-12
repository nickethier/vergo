package loop

import (
	"errors"
	"strconv"
)

var (
	ErrFuel    = errors.New("loop exhausted len+1 steps")
	ErrInvalid = errors.New("loop operation outside checked index domain")
)

// Eval runs at most len(xs)+1 header visits, including the final return.
// ErrFuel records an inconclusive run. ErrInvalid marks an out-of-bounds
// read or arithmetic outside the modeled nonnegative Go int domain.
func Eval(p *Program, xs []uint64, key uint64) (int, error) {
	if err := Validate(p); err != nil {
		return 0, err
	}
	s := state{helper: p.Helper, xs: xs, key: key, limit: maxIndex(p.Bits)}
	if uint64(len(xs)) > s.limit {
		return 0, ErrInvalid
	}
	s.slots = [2]uint64{0, uint64(len(xs))} // Canonical initialization checked above.
	for fuel := uint64(len(xs)) + 1; fuel > 0; fuel-- {
		n := p.Step
		for n.Kind == "branch" {
			cond, err := s.expr(n.Cond)
			if err != nil {
				return 0, err
			}
			if cond != 0 {
				n = n.Yes
			} else {
				n = n.No
			}
		}
		a, err := s.expr(n.A)
		if err != nil {
			return 0, err
		}
		if n.Kind == "return" {
			if p.MissMinusOne && a == uint64(len(xs)) {
				return -1, nil
			}
			if a > maxIndex(strconv.IntSize) {
				return 0, ErrInvalid
			}
			return int(a), nil
		}
		// Evaluate both back-edge arguments against the old header values.
		b, err := s.expr(n.B)
		if err != nil {
			return 0, err
		}
		s.slots = [2]uint64{a, b}
	}
	return 0, ErrFuel
}

type state struct {
	helper     *Helper
	xs         []uint64
	key, limit uint64
	slots      [2]uint64
}

func (s *state) expr(e *Expr) (uint64, error) {
	switch e.Kind {
	case "midpoint":
		return s.expr(s.helper.Body)
	case "lo":
		return s.slots[0], nil
	case "hi":
		return s.slots[1], nil
	case "key":
		return s.key, nil
	case "len":
		return uint64(len(s.xs)), nil
	case "const":
		return strconv.ParseUint(e.Value, 10, 64)
	}
	x, err := s.expr(e.X)
	if err != nil {
		return 0, err
	}
	if e.Kind == "read" {
		if x >= uint64(len(s.xs)) {
			return 0, ErrInvalid
		}
		return s.xs[x], nil
	}
	y, err := s.expr(e.Y)
	if err != nil {
		return 0, err
	}
	var yes bool
	switch e.Kind {
	case "+":
		if x > s.limit-y {
			return 0, ErrInvalid
		}
		return x + y, nil
	case "-":
		if x < y {
			return 0, ErrInvalid
		}
		return x - y, nil
	case "/":
		return x / y, nil // Validate requires a positive constant.
	case "<":
		yes = x < y
	case "<=":
		yes = x <= y
	case ">":
		yes = x > y
	case ">=":
		yes = x >= y
	case "==":
		yes = x == y
	case "!=":
		yes = x != y
	default:
		return 0, ErrInvalid
	}
	if yes {
		return 1, nil
	}
	return 0, nil
}
