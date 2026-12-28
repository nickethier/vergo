package core

import (
	"errors"
	"fmt"
	"strings"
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

// FaultSite identifies an occurrence without relying on source locations or
// node addresses. Block is the entry, step or shared block path used by Obligations. The
// terminator follows the block's ordered checks at index len(Checks).
// Visit counts completed next transitions in this invocation.
type FaultSite struct {
	Package, Function, Block, Operation string
	Index                               int
	Visit                               uint64
}

// Execution records one occurrence for the failing operation, followed
// by its call sites from the innermost frame out. No sites are synthesized
// for invalid inputs, successful returns or host resource errors.
type Execution struct {
	Outcome
	Trace []FaultSite
}

// Validation bounds the depth of both ordinary and storage blocks.
// Delay constructing diagnostic paths until an operation actually fails.
type cursor struct {
	target int
	path   [maxIRDepth + 1]bool
	depth  int
	visit  uint64
}

func (c *cursor) branch(yes bool) {
	c.path[c.depth] = yes
	c.depth++
}

// A shared continuation has its own path. Incoming branches do not
// contribute to the depth of its body or consume a loop visit.
func (c *cursor) jump(target int) {
	c.target = target
	c.depth = 0
}

func (c *cursor) next() {
	c.visit++
	c.jump(0)
}

func (c *cursor) site(p *Program, op string, index int) FaultSite {
	var block strings.Builder
	if c.target != 0 {
		fmt.Fprintf(&block, "block.%d", c.target)
	} else if c.visit == 0 {
		block.WriteString("entry")
	} else {
		block.WriteString("step")
	}
	for _, yes := range c.path[:c.depth] {
		if yes {
			block.WriteString(".yes")
		} else {
			block.WriteString(".no")
		}
	}
	return FaultSite{Package: p.Package, Function: p.Function, Block: block.String(), Operation: op, Index: index, Visit: c.visit}
}

// Observe executes a validated program, optionally overriding the outer
// visit budget. Execute and ExecuteFuel project the same observation.
func Observe(p *Program, args []Value, limit *int) (Execution, error) {
	if limit != nil && *limit < 0 {
		return Execution{}, fmt.Errorf("negative visit budget: %w", ErrInvalid)
	}
	return evaluate(p, args, limit)
}

// Execute runs with the default visit budget. Only evaluation errors, including
// malformed inputs and unsupported model operations, return a non-nil error.
func Execute(p *Program, args []Value) (Outcome, error) {
	r, err := Observe(p, args, nil)
	return r.Outcome, err
}

// ExecuteFuel overrides the outermost visit budget, including the final exit
// check. Explicit-fuel calls share visits, legacy loops keep separate budgets.
func ExecuteFuel(p *Program, args []Value, fuel int) (Outcome, error) {
	r, err := Observe(p, args, &fuel)
	return r.Outcome, err
}

// ExecuteValid is ExecuteFuel for a program that Validate has accepted. Many
// calls of one program need not check it again. The results of calls to unknown
// code come from answer.
func ExecuteValid(p *Program, args []Value, fuel int, answer func(Answer) Value) (Outcome, error) {
	r, err := evaluateValid(p, args, &fuel, answer)
	return r.Outcome, err
}

// Decode the return convention at every call boundary. The first fault's
// cause and payload travel separately from the caller's snapshot projection.
func (p *Program) exit(site FaultSite, values []Value, err error) (Execution, error) {
	o, err := p.outcome(values, err)
	if err != nil || o.Status == Returned {
		return Execution{Outcome: o}, err
	}
	return Execution{Outcome: o, Trace: []FaultSite{site}}, nil
}

func (p *Program) outcome(values []Value, err error) (Outcome, error) {
	switch err {
	case ErrRepresentation:
		return Outcome{Status: Rejected, Cause: err}, nil
	case ErrFuel:
		return Outcome{Status: Exhausted, Cause: err}, nil
	case ErrPanic, ErrNegativeShift, ErrDivideByZero, ErrBounds, ErrRange:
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
