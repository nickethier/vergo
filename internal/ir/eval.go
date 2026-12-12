package ir

import "errors"

// ErrDivideByZero represents Go's integer division or remainder panic.
var ErrDivideByZero = errors.New("integer divide by zero")

// Eval executes a validated scalar program. Booleans use 0 and 1. Only
// operations in visited blocks execute, preserving short-circuit behavior.
func Eval(p *Program, inputs []uint64) (uint64, error) {
	if err := Validate(p); err != nil {
		return 0, err
	}
	if len(inputs) != len(p.Inputs) {
		return 0, errors.New("incorrect number of inputs")
	}
	values := make(map[int]uint64, len(inputs))
	for i, x := range inputs {
		if p.Inputs[i] == "bool" && x > 1 {
			return 0, errors.New("boolean input must be 0 or 1")
		}
		values[i] = x
	}
	var args []uint64
	for b := 0; ; {
		block := p.Blocks[b]
		for i, param := range block.Params {
			values[param.ID] = args[i]
		}
		for _, op := range block.Ops {
			v, err := evalOp(op, values)
			if err != nil {
				return 0, err
			}
			values[op.ID] = v
		}
		t := block.Term
		if t.Kind == "return" {
			return values[t.Value], nil
		}
		index := 0
		if t.Kind == "if" && values[t.Value] == 0 {
			index = 1
		}
		edge := t.Edges[index]
		args = args[:0]
		for _, id := range edge.Args {
			args = append(args, values[id])
		}
		b = edge.Target
	}
}

func evalOp(op Op, values map[int]uint64) (uint64, error) {
	if op.Kind == "const" {
		return constant(op.Type, op.Value)
	}
	x := values[op.Args[0]]
	if op.Kind == "!" {
		return 1 - x, nil
	}
	y := values[op.Args[1]]
	if (op.Kind == "/" || op.Kind == "%") && y == 0 {
		return 0, ErrDivideByZero
	}
	var ok bool
	switch op.Kind {
	case "+":
		return x + y, nil
	case "-":
		return x - y, nil
	case "*":
		return x * y, nil
	case "/":
		return x / y, nil
	case "%":
		return x % y, nil
	case "==":
		ok = x == y
	case "!=":
		ok = x != y
	case "<":
		ok = x < y
	case "<=":
		ok = x <= y
	case ">":
		ok = x > y
	case ">=":
		ok = x >= y
	default:
		return 0, errors.New("unsupported operator")
	}
	if ok {
		return 1, nil
	}
	return 0, nil
}
