package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Error methods often put the message of another error into their own:
//
//	func (e *OpError) Error() string { return e.Op + ": " + e.Err.Error() }
//
// Vergo has no model of such a text, but formatting the error only has to be
// harmless. So where errors are records, a quiet method is enough. It has no
// loop, changes nothing but its own variables, and calls only methods and
// functions that are harmless too. It can panic, for example if e.Err is nil,
// and fmt turns that into text.

// quietNotes says what the harmlessness of some code rests on.
type quietNotes struct {
	quiet   bool
	outside bool // It runs methods of errors that it does not know.
	panics  bool // A method can panic, which only fmt handles.
}

// note adds n to what the graph rests on. checked compares it with the methods
// of the errors that the graph makes.
func (g *graph) note(n quietNotes) {
	g.outsideError = g.outsideError || n.outside
	g.panickyError = g.panickyError || n.panics
}

// quietFunction looks at f, a method that fmt calls or a function that such a
// method calls.
func (g *graph) quietFunction(f *ssa.Function) bool {
	n, done := g.errors.quiet[f]
	if !done {
		g.errors.quiet[f] = quietNotes{} // Recursion might not end.
		h := g.fresh()
		h.variants = g.variants
		if h.quietBody(f) {
			n = quietNotes{true, h.outsideError, true}
		}
		g.errors.quiet[f] = n
	}
	g.note(n)
	return n.quiet
}

func (g *graph) quietBody(f *ssa.Function) bool {
	if f == nil || f.Pkg == nil || f.Signature.TypeParams().Len()+f.Signature.RecvTypeParams().Len() != 0 {
		return false
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || f.Recover != nil {
		return false
	}
	calls := g.errorfCalls(f, func(t types.Type) types.Type { return t })
	for _, b := range f.Blocks {
		if slices.ContainsFunc(b.Preds, b.Dominates) {
			return false
		}
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Alloc, *ssa.BinOp, *ssa.ChangeInterface, *ssa.ChangeType, *ssa.Convert, *ssa.Extract, *ssa.Field, *ssa.FieldAddr,
				*ssa.If, *ssa.Index, *ssa.IndexAddr, *ssa.Jump, *ssa.Phi, *ssa.Return, *ssa.Slice:
			case *ssa.MakeInterface:
				if g.boxedProblem(v.X.Type()) != "" {
					return false
				}
			case *ssa.UnOp:
				if v.Op == token.ARROW {
					return false
				}
			case *ssa.Store:
				if !ownStorage(v.Addr) {
					return false
				}
			case *ssa.Call:
				if !g.quietCall(v, calls) {
					return false
				}
			default:
				return false
			}
		}
	}
	return true
}

// ownStorage reports whether addr is in a variable of the function itself.
func ownStorage(addr ssa.Value) bool {
	for {
		switch a := addr.(type) {
		case *ssa.Alloc:
			return true
		case *ssa.FieldAddr:
			addr = a.X
		case *ssa.IndexAddr:
			addr = a.X
		default:
			return false
		}
	}
}

func (g *graph) quietCall(c *ssa.Call, calls *errorfCalls) bool {
	if b, ok := c.Call.Value.(*ssa.Builtin); ok {
		return b.Name() == "len"
	}
	if c.Call.IsInvoke() {
		g.outsideError = true
		return isError(c.Call.Value.Type()) && c.Call.Method.Name() == "Error"
	}
	f := c.Call.StaticCallee()
	if errorConstructor(f) || textConstructor(f) {
		// The errors among the arguments can come from anywhere.
		g.outsideError = true
		return calls.refused[c] == "" && !calls.prints[c]
	}
	for _, name := range []string{"Itoa", "FormatInt", "FormatUint", "FormatBool", "Quote"} {
		if standardCall(c, "strconv", name) {
			return true
		}
	}
	return f != nil && g.quietFunction(f)
}
