package core

import (
	"maps"
	"math"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

const (
	parseFloatName       = "strconv.ParseFloat"
	ParseFloatKey        = "parse_float64"
	ParseFloatAssumption = "strconv.ParseFloat(s, 64) returns without panicking or changing other state the checked code uses. Each call can return any float64 on success, including NaN, infinities and signed zero. On failure it returns positive zero or either infinity and a non-nil error. Only error nilness is modeled. The proof does not relate the result to the input text, rounding or any other call."
)

func parseFloatCall(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == "strconv" && f.Pkg.Func("ParseFloat") == f
}

// Take a fresh pair from the world. Keep all successful bit patterns.
// On error retain either infinity and replace every other value by +0.
// This reaches every allowed pair without adding a premise to Lean.
func (l *lowering) parseFloat(b *ssa.BasicBlock, j int, env bindings, c *ssa.Call, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	if !l.unknownHere() || len(c.Call.Args) != 2 {
		return nil, l.fail(c, "strconv.ParseFloat outside the checked package")
	}
	if width, ok := constantIndex(c.Call.Args[1]); !ok || width != 64 {
		return nil, l.fail(c, "strconv.ParseFloat requires a constant bitSize of 64")
	}
	if l.answers() {
		return nil, l.fail(c, "strconv.ParseFloat models only whether the error is nil")
	}
	pair, err := l.unknownAnswer(c, parseFloatName, c.Type())
	if err != nil {
		return nil, err
	}
	x, failed := pair.Args[0], pair.Args[1]
	if !l.work.charge(2*(1+len(b.Instrs)-j), maxIRSize) {
		return nil, l.fail(c, "excessive path expansion").because(errLimit)
	}
	resume := func(path bindings, value *Expr, nonNil bool) (*Node, error) {
		path[c] = &Expr{Op: answers, Type: "tuple", Args: []*Expr{value, {Op: "const", Type: errorFlag, Value: strconv.FormatBool(nonNil)}}}
		return l.walkTail(b, j+1, path, nil, nil)
	}
	ok := &Expr{Op: "==", Type: "bool", Args: []*Expr{failed, {Op: "const", Type: errorFlag, Value: "false"}}}
	return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, ok, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		if edge == 0 {
			return resume(path, x, false)
		}
		word := func(n uint64) *Expr { return &Expr{Op: "const", Type: "uint64", Value: strconv.FormatUint(n, 10)} }
		bits := &Expr{Op: "float-bits", Type: "uint64", Args: []*Expr{x}}
		magnitude := &Expr{Op: "&", Type: "uint64", Args: []*Expr{bits, word(math.MaxInt64)}}
		infinite := &Expr{Op: "==", Type: "bool", Args: []*Expr{magnitude, word(math.Float64bits(math.Inf(1)))}}
		return walkBranch(&Node{}, infinite, path, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			if edge == 0 {
				return resume(path, x, true)
			}
			return resume(path, &Expr{Op: "const", Type: "float64", Value: "0"}, true)
		})
	})
}
