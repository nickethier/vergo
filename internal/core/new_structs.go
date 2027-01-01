package core

import (
	"fmt"
	"go/types"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A function can return a pointer to a struct that it made. Nothing else holds
// the address when the function returns, so the model returns the contents and
// the caller treats the result like a struct in its own variable. A function
// with an error result can also return nil, but only beside a non-nil error.
// nil_results.go checks that.

const (
	NewStructsAssumptionKey = "new_structs"
	NewStructsAssumption    = "Each pointer result is non-nil and points to a new struct that nothing else can reach. The model returns its contents and does not describe its address. A slice in the struct can share memory with an argument or with another result. Allocation succeeds."
)

// structPointer returns the struct type that a pointer of type t points to.
func structPointer(t types.Type) *types.Named {
	if isLocation(t) {
		return nil // Its fields say nothing that a model could use.
	}
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	named, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || !packageType(named) {
		return nil
	}
	if _, ok := named.Underlying().(*types.Struct); !ok {
		return nil
	}
	return named
}

func hasPointerReceiver(sig *types.Signature) bool {
	if sig.Recv() == nil {
		return false
	}
	_, ok := types.Unalias(sig.Recv().Type()).(*types.Pointer)
	return ok
}

// returnsNew reports whether result i of f is a pointer that every return takes
// from a struct made in f, or from a call of another such function. A nil also
// counts if f has an error result, and mayBeNil is then true. It does not check
// what else f does with the address, or that an error goes with each nil.
// checkLocalStruct and checkNilReturn do that when f is lowered.
func returnsNew(f *ssa.Function, i int) (ok, mayBeNil bool) { return returnsNewIn(f, i, 0) }

func returnsNewIn(f *ssa.Function, i, depth int) (ok, mayBeNil bool) {
	sig := f.Signature
	if f.Pkg == nil || f.Parent() != nil || depth >= 32 || i >= sig.Results().Len() || structPointer(sig.Results().At(i).Type()) == nil {
		return false, false
	}
	if hasPointerReceiver(sig) {
		return false, false // Its log is about the receiver.
	}
	buildBody(f)
	withError := isError(sig.Results().At(sig.Results().Len() - 1).Type())
	for _, b := range f.Blocks {
		if len(b.Instrs) == 0 {
			return false, false
		}
		ret, isReturn := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !isReturn {
			continue
		}
		switch v := ret.Results[i].(type) {
		case *ssa.Alloc:
			ok = true
		case *ssa.Const:
			if !withError {
				return false, false
			}
			mayBeNil = true
		case *ssa.Call, *ssa.Extract:
			c, index := resultOf(v)
			if c == nil || c.Call.StaticCallee() == nil {
				return false, false
			}
			made, null := returnsNewIn(c.Call.StaticCallee(), index, depth+1)
			if !made {
				return false, false
			}
			ok, mayBeNil = true, mayBeNil || null && withError
		default:
			return false, false
		}
	}
	return ok, ok && mayBeNil
}

// resultOf returns the call that v is a result of, and which result.
func resultOf(v ssa.Value) (*ssa.Call, int) {
	switch v := v.(type) {
	case *ssa.Call:
		return v, 0
	case *ssa.Extract:
		c, _ := v.Tuple.(*ssa.Call)
		return c, v.Index
	}
	return nil, 0
}

// newStruct reports whether v is a pointer to a new struct that a call returned.
func newStruct(v ssa.Value) bool {
	c, i := resultOf(v)
	if c == nil || structPointer(v.Type()) == nil {
		return false
	}
	f := c.Call.StaticCallee()
	if f == nil {
		return false
	}
	ok, _ := returnsNew(f, i)
	return ok
}

// returned reports whether f returns the address v itself.
func returned(v ssa.Value) bool {
	return v.Referrers() != nil && slices.ContainsFunc(*v.Referrers(), func(ref ssa.Instruction) bool {
		_, ok := ref.(*ssa.Return)
		return ok
	})
}

// newResult returns the model of a pointer result of l.f, or "" if it might not
// point to a new struct.
func (l *lowering) newResult(i int) string {
	ok, mayBeNil := returnsNew(l.f, i)
	if !ok {
		return ""
	}
	t := l.typ(structPointer(l.f.Signature.Results().At(i).Type()))
	if t != "" {
		l.p.NewResults = append(l.p.NewResults, i)
		if mayBeNil {
			l.p.NilResults = append(l.p.NilResults, i)
		}
	}
	return t
}

// checkReturned rejects a return that gives the caller one struct twice.
func (l *lowering) checkReturned(ret *ssa.Return, v ssa.Value) error {
	n := 0
	for _, r := range ret.Results {
		if r == v {
			n++
		}
	}
	if n > 1 {
		return l.fail(ret, "address of a local struct returned twice").because(errBorrow)
	}
	return nil
}

// newStructCall binds the new structs that a call returned. The caller checked
// their uses if and only if it numbered them.
func (l *lowering) newStructCall(c *ssa.Call, e *Expr, q *Program) error {
	if len(q.NewResults) == 0 {
		return nil
	}
	if len(q.Results) == 1 {
		if l.structs[c] == 0 && !onlyError(c) {
			return l.fail(c, "function that returns a pointer to a new struct called in an unsupported context")
		}
		e.Type = q.Results[0]
		return nil
	}
	seen := map[int]bool{}
	for _, ref := range *c.Referrers() {
		x, ok := ref.(*ssa.Extract)
		if !ok || !slices.Contains(q.NewResults, x.Index) {
			continue
		}
		if l.structs[x] == 0 && !onlyError(x) || seen[x.Index] {
			return l.fail(c, "function that returns a pointer to a new struct called in an unsupported context")
		}
		seen[x.Index] = true
	}
	return nil
}

func (p *Program) validateNewResults() error {
	if len(p.NewResults) == 0 {
		if len(p.NilResults) != 0 {
			return fmt.Errorf("nil results without new structs")
		}
		return nil
	}
	if !p.localStructs() {
		return fmt.Errorf("new structs returned without a log")
	}
	previous := -1
	for _, i := range p.NewResults {
		if i <= previous || i >= len(p.Results) {
			return fmt.Errorf("invalid new struct result %d", i)
		}
		if _, ok := p.Records[p.Results[i]]; !ok {
			return fmt.Errorf("new struct result %d is not a struct", i)
		}
		previous = i
	}
	return p.validateNilResults()
}

// newStructs lists the structs that the calls in n return, each once.
func (p *Program) newStructs(n *Node) []*Expr {
	var out []*Expr
	for _, e := range n.Checks {
		if e.Op != "call" {
			continue
		}
		q := p.callee(e.ID)
		for _, i := range q.NewResults {
			out = append(out, callResult(e, q.Results[i], i))
		}
	}
	return out
}

// returnsStates reports whether each new struct that n returns has the contents
// that the log left in a struct of its own.
func (b *bodyValidator) returnsStates(n *Node, states []*Expr) bool {
	states = slices.Clone(states)
	for _, i := range b.p.NewResults {
		if b.returnsNil(n, i) {
			continue
		}
		j := slices.IndexFunc(states, func(s *Expr) bool { return s != nil && reflect.DeepEqual(s, n.Values[i]) })
		if j < 0 {
			return false
		}
		states = slices.Delete(states, j, j+1)
	}
	return true
}
