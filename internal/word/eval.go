package word

import (
	"fmt"
	"strconv"
)

func Validate(p *Program) error {
	if p == nil || p.Bits != 32 && p.Bits != 64 || len(p.Code) > 128 {
		return fmt.Errorf("invalid word program, width or code size")
	}
	for i, inst := range p.Code {
		if inst.X < 0 || inst.X >= i+3 || inst.Y < 0 || inst.Y >= i+3 {
			return fmt.Errorf("invalid operand at instruction %d", i)
		}
		switch inst.Op {
		case "const", ">>", "<<":
			n, err := strconv.ParseUint(inst.Literal, 10, 64)
			if err != nil || strconv.FormatUint(n, 10) != inst.Literal || inst.Y != 0 || inst.Op == "const" && inst.X != 0 {
				return fmt.Errorf("invalid literal at instruction %d", i)
			}
		case "+", "-", "&", "|", "^", "&^":
			if inst.Literal != "" {
				return fmt.Errorf("unexpected literal at instruction %d", i)
			}
		default:
			return fmt.Errorf("unsupported word opcode %q", inst.Op)
		}
	}
	for _, id := range p.Return {
		if id < 0 || id >= len(p.Code)+3 {
			return fmt.Errorf("invalid return operand %d", id)
		}
	}
	return nil
}

// Eval retains machine wrapping independently of the contract's carry bound.
func Eval(p *Program, x, y, c uint64) (uint64, uint64, error) {
	if err := Validate(p); err != nil {
		return 0, 0, err
	}
	values := []uint64{x, y, c}
	for _, inst := range p.Code {
		a, b := values[inst.X], values[inst.Y]
		var v uint64
		switch inst.Op {
		case "const", ">>", "<<":
			n, _ := strconv.ParseUint(inst.Literal, 10, 64)
			switch inst.Op {
			case "const":
				v = n
			case ">>":
				v = a >> n
			case "<<":
				v = a << n
			}
		case "+":
			v = a + b
		case "-":
			v = a - b
		case "&":
			v = a & b
		case "|":
			v = a | b
		case "^":
			v = a ^ b
		case "&^":
			v = a &^ b
		}
		values = append(values, v)
	}
	return values[p.Return[0]], values[p.Return[1]], nil
}
