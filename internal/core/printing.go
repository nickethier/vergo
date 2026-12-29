package core

import (
	"go/constant"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// fmt.Errorf("%T is no number", v) has a model for every v, because fmt only
// asks for the type of v. For other verbs, fmt can call a method of v. If the
// type of v is unknown, v comes from outside the checked code, and a named
// assumption covers the method. Otherwise some function of the graph has put v
// into an interface, and loudValue looks at each type for which one does that.

// unknownBox reports whether v, an argument of fmt.Errorf, was an interface
// other than error before the call.
func unknownBox(v ssa.Value) bool {
	switch v.(type) {
	case *ssa.MakeInterface, *ssa.ChangeInterface, *ssa.Const:
		return false
	}
	return types.IsInterface(v.Type())
}

// anyList reports whether v is a list of arguments that a function passes on, as
// in fmt.Errorf(format, args...).
func anyList(v ssa.Value) bool {
	list, ok := v.Type().Underlying().(*types.Slice)
	if !ok {
		return false
	}
	t, ok := list.Elem().Underlying().(*types.Interface)
	return ok && t.Empty()
}

// printsUnknown reports whether c, a call of fmt.Errorf or fmt.Sprintf, can run
// a method of an argument whose type the call does not show.
func printsUnknown(c *ssa.Call) bool {
	if parts, _ := errorfParts(c); parts == nil {
		return true // The list can be longer than the format.
	}
	for _, ref := range *c.Call.Args[printedList(c.Call.StaticCallee())].(*ssa.Slice).X.Referrers() {
		if cell, ok := ref.(*ssa.IndexAddr); ok && unknownBox((*cell.Referrers())[0].(*ssa.Store).Val) && !printsType(c, cell) {
			return true
		}
	}
	return false
}

// printsType reports whether c writes only the type of the argument in cell. It
// then calls no method of it.
func printsType(c *ssa.Call, cell *ssa.IndexAddr) bool {
	verbs, ok := formatVerbs(c)
	at, isConst := constantIndex(cell.Index)
	// fmt also prints the arguments that have no verb.
	return ok && isConst && int64(len(verbs)) == derefType(cell.X.Type()).Underlying().(*types.Array).Len() && verbs[at] == 'T'
}

// formatVerbs returns the verb for each argument of c in order. It fails for a
// format that is not a constant or that names its arguments in another way.
func formatVerbs(c *ssa.Call) (verbs []byte, ok bool) {
	if f := c.Call.StaticCallee(); writesLog(f) && f.Name() != "Printf" {
		return nil, false // It has no format.
	}
	format, isConst := c.Call.Args[0].(*ssa.Const)
	if !isConst || format.Value == nil || format.Value.Kind() != constant.String {
		return nil, false
	}
	for rest := constant.StringVal(format.Value); ; {
		_, after, found := strings.Cut(rest, "%")
		if !found {
			return verbs, true
		}
		after = strings.TrimLeft(after, "+-# 0123456789.")
		if after == "" || strings.ContainsRune("*[", rune(after[0])) {
			return nil, false
		}
		if after[0] != '%' {
			verbs = append(verbs, after[0])
		}
		rest = after[1:]
	}
}

// loudValue explains why printing a value that the graph puts into an interface
// may do more than build a string, if the graph prints values of unknown types.
func (g *graph) loudValue() error {
	if !g.printsOutside {
		return nil
	}
	for _, l := range g.lowered {
		for _, b := range l.f.Blocks {
			for _, inst := range b.Instrs {
				box, ok := inst.(*ssa.MakeInterface)
				if !ok || panicOnly(box) || l.errorf != nil && l.errorf.parts[box] != nil {
					continue // The call of fmt.Errorf itself checks its arguments.
				}
				if numError(box) {
					l.p.Erased |= erasedNumError
				} else if problem := l.argumentProblem(l.resolve(box.X.Type())); problem != "" {
					return l.errorFail(box, problem)
				}
			}
		}
	}
	return nil
}
