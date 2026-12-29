package core

import (
	"cmp"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// Many functions write to a log with log.Printf or slog.Info. A log has no place
// in the model. Vergo trusts that such a call returns and that it changes nothing
// that the checked code uses, and reports that as an assumption. The code that
// writes the log can come from anywhere, because a program can replace it. As for
// fmt.Errorf, the values may have no method that does more than build a text.

const logTrust = " writes to a log with a function of package log or log/slog. Vergo did not translate it. It assumes that every such call returns and changes nothing that the checked code uses."

// logFunctions are the functions that only write to a log, by package. Each has
// the position of its list of values. The text in front of it is the message.
var logFunctions = map[string]map[string]int{
	"log":      {"Print": 0, "Println": 0, "Printf": 1},
	"log/slog": {"Debug": 1, "Info": 1, "Warn": 1, "Error": 1, "DebugContext": 2, "InfoContext": 2, "WarnContext": 2, "ErrorContext": 2},
}

// writesLog reports whether f only writes to a log. It is a function in one of
// these packages, or a method of a logger with the same name.
func writesLog(f *ssa.Function) bool {
	if f == nil || f.Pkg == nil || f.Pkg.Func(f.Name()) != f && !logMethod(f) {
		return false
	}
	_, ok := logFunctions[f.Pkg.Pkg.Path()][f.Name()]
	return ok
}

// A logger that the code gets from outside is a dependency, see isDependency. The
// model only says whether it is nil, because then the call panics.

// logMethod reports whether f is a method of a logger that only writes to it.
func logMethod(f *ssa.Function) bool {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Signature.Recv() == nil || !isLogger(f.Signature.Recv().Type()) {
		return false
	}
	_, ok := logFunctions[f.Pkg.Pkg.Path()][f.Name()]
	return ok
}

// isLogger reports whether t is *log.Logger or *slog.Logger.
func isLogger(t types.Type) bool {
	p, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return false
	}
	named, ok := types.Unalias(p.Elem()).(*types.Named)
	return ok && named.Obj().Name() == "Logger" && named.Obj().Pkg() != nil && logFunctions[named.Obj().Pkg().Path()] != nil
}

// defaultLogger reports whether f returns the logger of its package. It is never
// nil, because nothing can replace it by nil without a panic.
func defaultLogger(f *ssa.Function) bool {
	return f.Name() == "Default" && f.Pkg != nil && logFunctions[f.Pkg.Pkg.Path()] != nil && f.Pkg.Func(f.Name()) == f
}

// usesLogger reports whether f reaches a call of such a method.
func usesLogger(f *ssa.Function) bool {
	for c := range unknownCallSites(f) {
		if logMethod(c.Call.StaticCallee()) {
			return true
		}
	}
	return false
}

// eraseLog removes a call that writes to a log, if its message has a model. A
// method call must have a logger that is not nil.
func (l *lowering) eraseLog(env bindings, c *ssa.Call) bool {
	if m := printedMessage(c); m != nil && !l.messageInput(env, m) {
		return false
	}
	l.p.Erased |= erasedLog
	return true
}

// writeLog lowers a call of a method of a logger that is not nil.
func (l *lowering) writeLog(env bindings, c *ssa.Call) error {
	if _, err := l.errorfPart(env, c); err != nil {
		return err
	}
	if !l.eraseLog(env, c) {
		return l.fail(c, "message for a log that has no model")
	}
	return nil
}

// printsText reports whether f is one of the functions that turn a list of
// values into a text, for an error or a log.
func printsText(f *ssa.Function) bool {
	return errorConstructor(f) || textConstructor(f) || writesLog(f)
}

// printedList returns the position of that list in a call of f.
func printedList(f *ssa.Function) int {
	if !writesLog(f) {
		return 1
	}
	at := logFunctions[f.Pkg.Pkg.Path()][f.Name()]
	if logMethod(f) {
		at++
	}
	return at
}

// printedMessage returns the text in front of the list, or nil.
func printedMessage(c *ssa.Call) ssa.Value {
	f := c.Call.StaticCallee()
	if f.Name() == "Print" || f.Name() == "Println" {
		return nil
	}
	return c.Call.Args[printedList(f)-1]
}

// logProblem explains why code that writes a log may do more than read a value
// of type t. Package log only formats it. The code behind slog gets the value
// itself, so it could change what the value leads to.
func logProblem(f *ssa.Function, t types.Type) string {
	if !writesLog(f) || f.Pkg.Pkg.Path() != "log/slog" {
		return ""
	}
	// checkHandovers does not look at logs.
	if why := cmp.Or(handedOver(t), sharedPart(t)); why != "" {
		return "log/slog gets " + why + ", and could change what it leads to"
	}
	methods := types.NewMethodSet(t)
	for _, name := range []string{"LogValue", "MarshalText", "AppendText", "MarshalJSON"} {
		if methods.Lookup(nil, name) != nil {
			return "log/slog may call the " + name + " method of " + types.TypeString(types.Unalias(t), (*types.Package).Name)
		}
	}
	return ""
}
