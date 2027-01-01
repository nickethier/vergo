package core

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/constant"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// Code can ask for the message of an error, as in errors.New(s).Error() == s.
// The record of errors then has one more field, Message. It counts only for an
// error with a Kind that is not listed: one from errors.New, from fmt.Errorf or
// from outside. The declaration of a variable says what the message of the
// others is, and for a listed type the code of its Error method does. So a
// path has to find out the Kind before it reads a message.
//
// All types that the call graph turns into errors are listed in this model. Vergo
// uses it only for a function that has no other.

const (
	noMessage = "message of an error, which is not modeled"

	ErrorTextsAssumption = "An error is modeled as what it is and what it wraps, as far as the code asks with ==, errors.Is, errors.As or a type assertion, and as its message. errors.New and fmt.Errorf return new errors. The message of an error from errors.New is the text that it got."

	// ErrorText is what Vergo assumes about the errors that fmt writes.
	ErrorText = "fmt.Errorf returns an error whose message is the text that fmt.Sprintf makes from the same format and arguments, with %w in place of %v. Both write an error among the arguments as its message. They write a nil error as <nil> for %v, %!s(<nil>) for %s and %!w(<nil>) for %w."
)

// asksText reports whether a function has no model because it needs a message.
func asksText(err error) bool { return errors.Is(err, errMessage) }

// errorTexts reports whether errors have messages in this model.
func (g *graph) errorTexts() bool { return g != nil && g.answers() && g.variants.errors.texts }

func (p *Program) hasErrorTexts() bool {
	return p.Records[errorRecord].Message != 0 || slices.ContainsFunc(p.Callees, (*Program).hasErrorTexts)
}

// knowsErrors reports whether errors.New keeps its argument, and the Error method
// of what it returns gives it back, in the Go release of this program. It also
// does if no code of the program uses package errors.
func (t *sourceTable) knowsErrors(program *ssa.Program) bool {
	if t == nil {
		return false
	}
	if program.ImportedPackage("errors") == nil {
		return true
	}
	if t.messages == nil {
		known := false
		for p := range t.packages {
			if p.Path() == "errors" {
				known = t.plainErrors(p)
			}
		}
		t.messages = &known
	}
	return *t.messages
}

func (t *sourceTable) plainErrors(p *types.Package) bool {
	name, ok := p.Scope().Lookup("errorString").(*types.TypeName)
	if !ok {
		return false
	}
	make, ok := p.Scope().Lookup("New").(*types.Func)
	st, isStruct := name.Type().Underlying().(*types.Struct)
	message := types.NewMethodSet(types.NewPointer(name.Type())).Lookup(nil, "Error")
	if !ok || !isStruct || st.NumFields() != 1 || message == nil {
		return false
	}
	_, a := t.declaration(make)
	_, b := t.declaration(message.Obj().(*types.Func))
	return a != nil && b != nil && sourceKey(a.Body) == builderKey(`{return &errorString{text}}`) && sourceKey(b.Body) == builderKey(`{return e.s}`)
}

// declaredText is the message of an error from a declaration, or nil.
func (l *lowering) declaredText(o *errorOrigin) *Expr {
	c, ok := o.made.(*ssa.Call)
	if !ok || !l.errorTexts() {
		return nil
	}
	if errorConstructor(c.Call.StaticCallee()) {
		args, _ := textArguments(c)
		for _, a := range args {
			if load, ok := a.(*ssa.UnOp); ok {
				if v, ok := load.X.(*ssa.Global); ok && l.readsEarly(load, v) {
					return nil
				}
			}
		}
		text, err := l.errorfText(nil, c)
		if err != nil {
			return nil
		}
		return text
	}
	text, ok := c.Call.Args[0].(*ssa.Const)
	if !ok || text.Value == nil || text.Value.Kind() != constant.String {
		return nil
	}
	if s := constant.StringVal(text.Value); standardCall(c, "errors", "New") {
		return &Expr{Op: "const", Type: "string", Value: hex.EncodeToString([]byte(s))}
	}
	return nil
}

// textOf lists the errors whose messages inst writes or returns.
func (l *lowering) textOf(inst ssa.Instruction) []ssa.Value {
	c, ok := inst.(*ssa.Call)
	if !ok {
		return nil
	}
	if c.Call.IsInvoke() {
		if isError(c.Call.Value.Type()) && !l.messageOnly(c) {
			return []ssa.Value{c.Call.Value}
		}
		return nil
	}
	if !errorConstructor(c.Call.StaticCallee()) && l.textCall(c) == nil {
		return nil
	}
	args, _ := textArguments(c)
	return slices.DeleteFunc(args, func(v ssa.Value) bool { return v == nil || !isError(v.Type()) })
}

// textStep splits the path at an instruction that needs the message of an error,
// until it knows whether the error has one of the listed Kinds.
func (l *lowering) textStep(b *ssa.BasicBlock, j int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	for _, v := range l.textOf(b.Instrs[j]) {
		x := l.value(env, v)
		if x == nil || x.Type != errorRecord {
			continue // The instruction itself fails.
		}
		for kind := range 1 + len(l.p.Records[x.Type].Types) {
			if is, known := l.knownKind(x, kind); is {
				break
			} else if !known {
				return l.split(kindTest(l.field(x, variantKind), kind), b, j, env, checks, stores)
			}
		}
	}
	return nil, nil
}

// errorText is the message of error x, or what verb of fmt writes for it if it is
// nil. It returns nil for an error whose type is listed. The path knows the Kind.
func (l *lowering) errorText(x *Expr, verb byte) *Expr {
	r := l.p.Records[x.Type]
	if r.Message == 0 {
		return nil
	}
	for kind := range 1 + len(r.Types) {
		is, known := l.knownKind(x, kind)
		switch {
		case !known:
			return nil
		case !is:
		case kind == 0:
			text := "<nil>"
			if verb != 'v' {
				text = fmt.Sprintf("%%!%c(<nil>)", verb)
			}
			return &Expr{Op: "const", Type: "string", Value: hex.EncodeToString([]byte(text))}
		case kind <= len(l.variants.errors.vars):
			d, _ := l.variable(l.variants.errors.vars[kind-1])
			return l.declaredText(d.origin)
		default:
			return nil
		}
	}
	if x.Op != "struct" {
		l.p.Erased |= erasedOutside // It may come from outside.
	}
	return l.field(x, r.Message)
}

// errorfText is the message of the error that fmt.Errorf makes in call c, or nil
// if the model has no messages.
func (l *lowering) errorfText(env bindings, c *ssa.Call) (*Expr, error) {
	if !l.errorTexts() {
		return nil, nil
	}
	parts, problem := l.textParts(c)
	if problem != nil {
		return nil, l.errorFail(c, strings.Replace(problem.Error(), "fmt.Sprintf", "fmt.Errorf", 1)).because(problem)
	}
	text, err := l.joinedParts(env, c, parts)
	l.p.Erased |= erasedFormat | erasedErrorText
	return text, err
}

// readsMessage checks that a path that reads message e has found that the error
// has none of the listed Kinds.
func readsMessage(r Record, e *Expr, facts []errorFact) error {
	x := e.Args[0]
	kind := &Expr{Op: "field", Type: "uint8", ID: variantKind, Args: []*Expr{x}}
	if x.Op == "struct" {
		kind = x.Args[variantKind]
	}
	for n := range 1 + len(r.Types) {
		if is, known := r.knownKind(facts, kind, n); !known || is {
			return fmt.Errorf("the message of an error is read that may be nil or have a listed Kind")
		}
	}
	return nil
}

// messageMethods lists the Error methods of the types that the model lists for an
// error, or returns nil if the model has no messages. A type that it does not list
// comes from outside, and TrustedErrors says that its methods change nothing.
func (l *lowering) messageMethods() []*ssa.Function {
	if !l.errorTexts() {
		return nil
	}
	message := types.Universe.Lookup("error").Type().Underlying().(*types.Interface).Method(0)
	out := []*ssa.Function{}
	for _, t := range l.variants.types[errorRecord] {
		f, _ := variantMethod(l.f.Prog, t, message)
		out = append(out, f) // nil for a method that counts as one that writes
	}
	return out
}
