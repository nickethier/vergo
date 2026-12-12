package transition

import (
	"errors"
	"fmt"
	"strconv"
)

// ErrFuel means the step budget was insufficient, not that a loop diverges.
var ErrFuel = errors.New("transition budget exhausted")

// Eval interprets a byte loop. A header visit uses one unit of fuel even
// when the visit immediately returns. Program and inputs must remain stable.
func Eval(p *Program, inputs []uint8, fuel int) (uint8, error) {
	if err := Validate(p); err != nil {
		return 0, err
	}
	if p.Result != "uint8" {
		return 0, fmt.Errorf("byte evaluator requires a uint8 loop")
	}
	if len(inputs) != len(p.Inputs) {
		return 0, fmt.Errorf("got %d inputs, expected %d", len(inputs), len(p.Inputs))
	}
	s := byteState{inputs: inputs, slots: make([]uint8, len(p.Slots))}
	for i, b := range p.Slots {
		s.slots[i] = s.expr(b.Init)
	}
	next := make([]uint8, len(s.slots))
	for ; fuel > 0; fuel-- {
		n := p.Step
		for n.Kind == "branch" {
			if s.expr(n.Cond) == 1 {
				n = n.Yes
			} else {
				n = n.No
			}
		}
		if n.Kind == "return" {
			return s.expr(n.Values[0]), nil
		}
		// All right-hand sides read only the old state, including when two
		// assignments swap values or a later assignment depends on the first.
		for i, e := range n.Values {
			next[i] = s.expr(e)
		}
		next, s.slots = s.slots, next
	}
	return 0, ErrFuel
}

type byteState struct{ inputs, slots []uint8 }

// The validator permits comparisons only at branch roots. Encode their
// outcomes as 0/1 while leaving arithmetic in Go's modular uint8 domain.
func (s byteState) expr(e *Expr) uint8 {
	switch e.Kind {
	case "slot":
		return s.slots[e.Index]
	case "arg":
		return s.inputs[e.Index]
	case "const":
		n, _ := strconv.ParseUint(e.Value, 10, 8)
		return uint8(n)
	}
	x, y := s.expr(e.X), s.expr(e.Y)
	var ok bool
	switch e.Kind {
	case "+":
		return x + y
	case "-":
		return x - y
	case "<":
		ok = x < y
	case "<=":
		ok = x <= y
	case ">":
		ok = x > y
	case ">=":
		ok = x >= y
	case "==":
		ok = x == y
	case "!=":
		ok = x != y
	default:
		panic("unhandled validated byte operation")
	}
	if ok {
		return 1
	}
	return 0
}
