package core

import (
	"go/ast"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A function can return a list of functions, or of structs with functions:
//
//	func NewAtTimes(first AtTime, more ...AtTime) AtTimes {
//		return func() []AtTime { return append([]AtTime{first}, more...) }
//	}
//
// The code of such a function goes before the statement with the call. The copy
// then knows the list as if the code around the call had made it. Every call has
// that code again, so it gives new variables and a new list each time. Memory
// behind the last element is still the same for all lists that share it, because
// they share their spareRoom.
//
// This is for functions without another model, so that no earlier one changes.

// returnedList is the list that a call in the current statement gave.
type returnedList struct {
	list *functionVar
	end  int      // the length of copyUnit.pending with the code of the call
	last ast.Stmt // the last statement of that code, or nil
}

// withLists tries f again with calls that return lists of functions. err says why
// it has no other model.
func (g *graph) withLists(f *ssa.Function, err error, args []types.Type) (*Program, error) {
	obj, ok := f.Object().(*types.Func)
	if !ok || g.lists || g.pointers || g.values || g.copied || g.errors.sources == nil || !g.errors.sources.reason(obj).lists {
		return nil, err
	}
	h := g.fresh()
	h.rule, h.owned, h.lists = g.rule, g.owned, true
	p, other := h.known(f, args...)
	if other == nil {
		return p, nil
	}
	if strings.Contains(err.Error(), unknownList) || strings.Contains(err.Error(), unfollowedResult) {
		err = other
	}
	return nil, err
}

const (
	unknownList      = "Vergo cannot tell which functions are in this list"
	unfollowedResult = "a function that is returned is used in a way that Vergo does not follow"
)

// returnsList reports whether e calls a function that returns such a list.
func returnsList(info *types.Info, e *ast.CallExpr) bool {
	if info.Types[e.Fun].IsType() || info.Types[e.Fun].IsBuiltin() {
		return false
	}
	t := info.TypeOf(e)
	return isFunctionList(t) || isStructList(t)
}

// returnedList returns the list that the call e returns, or nil.
func (u *copyUnit) returnedList(e *ast.CallExpr) *functionVar {
	if !u.c.lists || !returnsList(u.src.info, e) {
		return nil
	}
	if done := u.returnedBy(e); done != nil {
		return done // Its code runs only once.
	}
	if _, name := libraryCall(u.src.info, e); name == "slices.Clone" {
		from := u.list(e.Args[0])
		if from == nil {
			return nil
		}
		return &functionVar{list: true, null: from.null, elements: from.elements, when: from.when, room: &spareRoom{}}
	}
	target := u.value(e.Fun, true)
	if target == nil || target.code == nil || target.code.decl == nil || target.code.loop != nil {
		return nil
	}
	if !u.canHoist(e) {
		u.fail(e.Pos(), "a call that returns a list of functions, in a statement that Vergo does not follow")
	}
	n, out := u.enter(target, e, true)
	if target.reads != nil && target.reads.version != target.version {
		u.fail(e.Pos(), "a call whose arguments change its struct with functions")
	}
	_, body := n.source()
	last, ok := body.List[len(body.List)-1].(*ast.ReturnStmt)
	if !ok || len(last.Results) > 1 {
		u.fail(e.Pos(), "a call of a function that does not end by returning one list of functions")
	}
	if returnsEarly(body) {
		u.fail(e.Pos(), "a function that returns a list of functions in more than one place")
	}
	var result *types.Var
	if id := parameterNames(target.code).results[0]; id != nil && id.Name != "_" {
		result = n.src.info.Defs[id].(*types.Var)
		if !isFunctionList(result.Type()) && !n.followsStruct(result) {
			u.fail(id.Pos(), "a named result with functions that Vergo does not follow")
		}
		out = append(out, n.remember(result, &functionVar{list: true, null: true}, false, id.Pos())...)
	}
	before := n.whole(&ast.BlockStmt{Lbrace: body.Lbrace, List: body.List[:len(body.List)-1], Rbrace: body.Rbrace})
	list := n.known[result]
	if len(last.Results) == 1 {
		n.roots = last.Results
		if list = n.list(last.Results[0]); list == nil {
			u.fail(last.Pos(), unknownList)
		}
	}
	if len(n.gives) != 0 {
		u.fail(e.Pos(), "a strings.Builder passed to a function that returns a list of functions")
	}
	kept, more := n.keep(list, last.Pos())
	code := slices.Concat(out, before.List, n.take(), more)
	u.pending = slices.Concat(u.pending, code)
	if u.lists == nil {
		u.lists = map[*ast.CallExpr]returnedList{}
	}
	done := returnedList{list: kept, end: len(u.pending)}
	if len(code) != 0 {
		done.last = code[len(code)-1]
	}
	u.lists[e] = done
	return kept
}

// returnedBy returns the list of the call e if the code of e is already before
// the current statement. An attempt that failed took its code away again.
func (u *copyUnit) returnedBy(e *ast.CallExpr) *functionVar {
	if done, ok := u.lists[e]; ok && (done.last == nil || done.end <= len(u.pending) && u.pending[done.end-1] == done.last) {
		return done.list
	}
	return nil
}
