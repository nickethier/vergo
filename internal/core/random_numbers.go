package core

import (
	"go/constant"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The functions of math/rand and math/rand/v2 return numbers that nobody can
// know in advance. The model of such a call takes a number from the world, as a
// call to unknown code does, see unknown_calls.go. So no two calls of a run have
// the same key, and a proof cannot use that they return the same number.
//
// The number from the world can be any of its type. The model then moves it into
// the range that Go documents, in a way that reaches every number there:
//
//	rand.Int64N(n)    panics if n <= 0, and is min(max(x, 0), n-1) otherwise
//	rand.Float64()    is max(x, 0) if that is below 1, and 0 otherwise
//
// So the range does not have to be an axiom in Lean. That Go keeps to it, and
// that a call changes nothing that the checked code can see, is the assumption
// in RandomNumbersAssumption.
//
// The methods of a *rand.Rand have no such model. They depend on a source that
// the code can choose, and two generators with one seed return the same numbers.

const (
	RandomNumbersKey        = "random_numbers"
	RandomNumbersAssumption = "The functions of math/rand and math/rand/v2 that the code calls return a number in the range that Go documents, and panic as documented if a limit is not positive. Each call can return any number in this range, unrelated to all other calls. They change nothing else that the checked code uses. The proof says nothing about how likely a number is."

	randomPackage = "math/rand"
)

// randomCall returns the name for reports if f makes a random number and has a
// model. It is that of the generic function for an instance of rand.N.
func randomCall(f *ssa.Function) string {
	if f == nil {
		return ""
	}
	obj, ok := f.Object().(*types.Func)
	if !ok || obj.Pkg() == nil || obj.Signature().Recv() != nil {
		return ""
	}
	path, name := obj.Pkg().Path(), obj.Name()
	known := false
	switch path {
	case randomPackage:
		known = slices.Contains([]string{"Int", "Intn", "Int31n", "Int63n", "Float32", "Float64"}, name)
	case randomPackage + "/v2":
		known = slices.Contains([]string{"Int", "IntN", "Int32N", "Int64N", "UintN", "Uint32N", "Uint64N", "N", "Float32", "Float64"}, name)
	}
	if !known {
		return ""
	}
	return path + "." + name
}

// isRandom reports whether name, which is that of an unknown call, is from
// randomCall.
func isRandom(name string) bool { return strings.HasPrefix(name, randomPackage) }

// randomNumber lowers the call c of the function name.
func (l *lowering) randomNumber(b *ssa.BasicBlock, j int, env bindings, c *ssa.Call, name string, checks *[]*Expr, stores []ReceiverStore) (*Node, error) {
	if !l.unknownHere() {
		return nil, l.fail(c, "random number in a function of the standard library")
	}
	t := l.typ(c.Type())
	if !number(t) && !float(t) {
		return nil, l.fail(c, "random number of a type without a model")
	}
	zero := &Expr{Op: "const", Type: t, Value: "0"}
	less := func(op string, x, y *Expr) *Expr { return &Expr{Op: op, Type: "bool", Args: []*Expr{x, y}} }
	// branch goes on after the call with a value for it on each side. A side
	// without one panics.
	branch := func(cond, yes, no *Expr, more ...*Expr) (*Node, error) {
		if !l.work.charge(1+len(b.Instrs)-j, maxIRSize) {
			return nil, l.fail(c, "excessive path expansion").because(errLimit)
		}
		return walkBranch(&Node{Checks: *checks, ReceiverStores: stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
			path[c] = yes
			if edge == 1 {
				if path[c], more = no, nil; no == nil {
					n := &Node{Kind: "panic"}
					l.p.locations.exits[n] = l.site(c)
					return n, nil
				}
			}
			return l.walkTail(b, j+1, path, more, nil)
		})
	}
	var limit *Expr
	if len(c.Call.Args) == 1 {
		if limit = l.value(env, c.Call.Args[0]); limit == nil || limit.Type != t {
			return nil, l.unresolvedArgument(c)
		}
	}
	x, err := l.unknownAnswer(c, name, c.Type())
	if err != nil {
		return nil, err
	}
	if float(t) {
		zero = floatConstant(t, constant.MakeInt64(0))
		// The larger of 0 and x is below 1 exactly if x is, and it is not a number
		// if x is none.
		x = &Expr{Op: "float-max", Type: t, Args: []*Expr{x, zero}}
		return branch(less("<", x, floatConstant(t, constant.MakeInt64(1))), x, zero)
	}
	if goInteger(t, l.p.Bits).signed {
		x = &Expr{Op: "max", Type: t, Args: []*Expr{x, zero}}
	}
	if limit == nil {
		env[c] = x
		return nil, nil
	}
	last := &Expr{Op: "-", Type: t, Args: []*Expr{limit, {Op: "const", Type: t, Value: "1"}}}
	var more []*Expr
	if operationCheck(last) != noCheck {
		l.p.locations.checks[last] = l.site(c)
		l.renderSite(last, c.Pos())
		more = append(more, last)
	}
	x = &Expr{Op: "min", Type: t, Args: []*Expr{x, last}}
	return branch(less("<", zero, limit), x, nil, more...)
}
