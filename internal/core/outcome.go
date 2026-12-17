package core

import (
	"errors"
	"fmt"
)

// ExecutionStatus describes an observation of a valid model. Zero is reserved
// for a failed evaluation, including rejected inputs and resource limits.
type ExecutionStatus uint8

const (
	Returned ExecutionStatus = iota + 1
	Panicked
	Exhausted
	Rejected // The adapter cannot represent this execution. No Go outcome follows.
)

// Outcome separates ordinary Go results from observable writes. PostState
// contains a receiver, a slice, snapshots in argument order, or the cell
// after cleanup. Absent state makes no claim about memory on failure.
//
// A panicking execution may have no modeled payload. A non-nil Payload with
// Word == 0 denotes panic(uint64(0)). Cause records the runtime fault or
// ErrFuel. Exhaustion is inconclusive about both termination and memory.
type Outcome struct {
	Status    ExecutionStatus
	Results   []Value
	PostState []Value
	Payload   *Value
	Cause     error
}

// ErrBounds distinguishes runtime bounds panics from rejected operations.
// Eval and EvalFuel retain their historical ErrInvalid for this case.
var ErrBounds = errors.New("bounds panic")

// ErrRepresentation marks an adapter guard, distinct from a source panic,
// a malformed argument, or a host evaluator resource limit.
var ErrRepresentation = errors.New("model representation guard failed")

// Execute runs with the default visit budget. Only evaluation errors, including
// malformed inputs and unsupported model operations, return a non-nil error.
// Inspect Status for modeled panics, rejection and exhaustion.
func Execute(p *Program, args []Value) (Outcome, error) {
	return p.outcome(evaluate(p, args, nil))
}

// ExecuteFuel overrides the outermost visit budget, as in EvalFuel.
func ExecuteFuel(p *Program, args []Value, fuel int) (Outcome, error) {
	if fuel < 0 {
		return Outcome{}, fmt.Errorf("negative visit budget: %w", ErrInvalid)
	}
	return p.outcome(evaluate(p, args, &fuel))
}

// Interpret the validated root's return convention once. Nested SSA calls
// still pass their declared tuples directly, including any borrowed state.
func (p *Program) outcome(values []Value, err error) (Outcome, error) {
	switch err {
	case ErrRepresentation:
		return Outcome{Status: Rejected, Cause: err}, nil
	case ErrFuel:
		return Outcome{Status: Exhausted, Cause: err}, nil
	case ErrPanic, ErrNegativeShift, ErrDivideByZero, ErrBounds:
		return Outcome{Status: Panicked, PostState: values, Cause: err}, nil
	case nil:
	default:
		return Outcome{}, err
	}
	sig := p.signature()
	o := Outcome{Status: Returned}
	if sig.end < len(values) {
		o.PostState = values[sig.end:]
	}
	if sig.first != 0 && values[0].Word != 0 {
		o.Status, o.Payload, o.Cause = Panicked, &values[1], ErrPanic
	} else {
		o.Results = values[sig.first:sig.end:sig.end]
	}
	return o, nil
}

// Preserve the original flat interface for proof fixtures and callers.
// Unwind models encode their panic explicitly in the tuple.
func (p *Program) legacy(o Outcome, err error) ([]Value, error) {
	if err != nil {
		return nil, err
	}
	if o.Payload != nil {
		return []Value{{Word: 1}, *o.Payload, {}, o.PostState[0]}, nil
	}
	if o.Status == Rejected || o.Cause == ErrBounds {
		return nil, ErrInvalid
	}
	if o.Cause != nil {
		return nil, o.Cause
	}
	if p.HasUnwind() {
		return []Value{{}, {}, o.Results[0], o.PostState[0]}, nil
	}
	return append(o.Results, o.PostState...), nil
}
