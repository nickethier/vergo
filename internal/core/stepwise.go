package core

import (
	_ "embed"
	"math/bits"
	"slices"
	"strconv"
)

//go:embed Stepwise.lean
var stepwiseSupport string

var stepwiseLemmas = []string{
	"Vergo.Stepwise.eval_yield", "Vergo.Stepwise.eval_branch",
	"Vergo.Stepwise.value_val", "Vergo.Stepwise.value_unary", "Vergo.Stepwise.value_binary",
	"Vergo.Stepwise.wrap_mod",
}

// stepwise reports whether the agreement proof of an acyclic function has to
// rewrite one step at a time. Loops and slice writers have proofs of their own.
func (p *Program) stepwise() bool {
	return p.Step == nil && !p.Writable && p.needsStepwise()
}

// Normally Lean's kernel unfolds both sides and compares them. It then
// counts down from a literal in a sum or a product, and evaluates a shift count
// computed from one, so with these it runs out of stack. Where one call asks
// about the error that another returns, or gets the result of a function whose
// calls make calls, it compares the inner call again for each use, which grows
// with every level. It also compares both calls after a branch in full, so it
// takes twice as long for each level of the code from long_branches.go.
func (p *Program) needsStepwise() bool {
	return p.SmallSteps && len(p.Callees) != 0 || p.repeatsCalls() || visitExpressions(p, func(e *Expr) bool {
		switch e.Op {
		case "+", "*":
			return slices.ContainsFunc(e.Args, largeLiteral)
		case "call":
			if e.ID >= 0 && p.hasErrors() && slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Op == "call" && a.Type == errorRecord }) {
				return true
			}
			if e.ID >= 0 && slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Op == "call" && a.ID >= 0 && p.Callees[a.ID].nestsCalls() }) {
				return true
			}
			return e.ID >= 0 && slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Op == "const" }) && p.Callees[e.ID].usesUint()
		}
		return false
	}) || slices.ContainsFunc(p.Callees, (*Program).needsStepwise)
}

// repeatsCalls reports whether many functions get the result of one that calls
// others, as when a rule builds a struct with options and then reads each field
// through a method. Comparing each of them at once takes too many steps, even if
// no call is nested deeply.
func (p *Program) repeatsCalls() bool {
	// By number, because a program that was stored and read again has a copy of an
	// expression for each use.
	readers := map[int]bool{}
	visitExpressions(p, func(e *Expr) bool {
		if e.Op == "call" && e.ID >= 0 && slices.ContainsFunc(e.Args, func(a *Expr) bool { return a.Op == "call" && a.ID >= 0 && len(p.Callees[a.ID].Callees) > 0 }) {
			readers[e.ID] = true
		}
		return false
	})
	return len(readers) > 5
}

// largeLiteral reports a constant that can exhaust the kernel's stack. The
// kernel still handled ten thousand and failed at a million.
func largeLiteral(e *Expr) bool {
	if e.Op != "const" || unsignedWidth(e.Type, 64) == 0 {
		return false
	}
	n, err := strconv.ParseUint(e.Value, 10, 64)
	return err == nil && bits.Len64(n) > 12
}

// nestsCalls reports whether p calls a function that calls another one.
func (p *Program) nestsCalls() bool {
	return slices.ContainsFunc(p.Callees, func(c *Program) bool { return len(c.Callees) > 0 })
}

func (p *Program) usesUint() bool {
	return visitExpressions(p, uintArithmetic) || slices.ContainsFunc(p.Callees, (*Program).usesUint)
}
