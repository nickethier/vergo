package core

import (
	_ "embed"
	"encoding/hex"
	"fmt"
	"go/constant"
	"go/types"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// decimalSupport defines the digits of a number, which formatted texts use.
//
//go:embed Decimal.lean
var decimalSupport string

// DecimalSource is the Lean module that defines the digits of a number.
func DecimalSource() string { return decimalSupport }

// decimalText is the text that fmt.Sprintf writes for a whole number. fmt finds
// out the types of its arguments while it runs, so its source has no model, and
// Vergo trusts the result: the format with each %s, %d and %v replaced by the
// text or by the digits of its argument. Reports name this assumption, and the
// tests compare it with real Go.
const decimalText = "decimal"

// textPart is a constant part of a formatted text, or one of its arguments.
type textPart struct {
	literal string
	arg     ssa.Value
}

// textParts returns the parts of the text that a call of fmt.Sprintf makes, or
// explains why it has no model.
func (l *lowering) textParts(c *ssa.Call) (parts []textPart, problem string) {
	format, ok := c.Call.Args[0].(*ssa.Const)
	if !ok || format.Value == nil || format.Value.Kind() != constant.String {
		return nil, "fmt.Sprintf with a format that is not a constant"
	}
	args, ok := textArguments(c)
	if !ok {
		return nil, "fmt.Sprintf with a slice of arguments"
	}
	rest := constant.StringVal(format.Value)
	for {
		literal, after, found := strings.Cut(rest, "%")
		if literal != "" {
			parts = append(parts, textPart{literal: literal})
		}
		if !found {
			break
		}
		if text, ok := strings.CutPrefix(after, "%"); ok {
			parts, rest = append(parts, textPart{literal: "%"}), text
			continue
		}
		if after == "" || !strings.ContainsRune("sdv", rune(after[0])) {
			return nil, "fmt.Sprintf with a verb other than %s, %d and %v"
		}
		if len(args) == 0 {
			return nil, "fmt.Sprintf whose verbs do not match its arguments"
		}
		if args[0] == nil {
			return nil, "fmt.Sprintf that writes an interface, such as an error"
		}
		if problem := l.verbProblem(after[0], l.resolve(args[0].Type())); problem != "" {
			return nil, problem
		}
		parts, args, rest = append(parts, textPart{arg: args[0]}), args[1:], after[1:]
	}
	if len(args) != 0 {
		return nil, "fmt.Sprintf whose verbs do not match its arguments"
	}
	return parts, ""
}

// verbProblem explains why verb writes a value of type t in another way than
// decimalText does. fmt calls the methods Error and String for %s and %v, and
// the method Format for every verb.
func (l *lowering) verbProblem(verb byte, t types.Type) string {
	name := types.TypeString(types.Unalias(t), (*types.Package).Name)
	methods := types.NewMethodSet(t)
	for _, method := range []string{"Format", "Error", "String"} {
		if methods.Lookup(nil, method) != nil && (method == "Format" || verb != 'd') {
			return fmt.Sprintf("fmt.Sprintf calls the %s method of %s", method, name)
		}
	}
	b, ok := t.Underlying().(*types.Basic)
	text, number := ok && b.Info()&types.IsString != 0, ok && b.Info()&types.IsInteger != 0
	if verb == 's' && !text || verb == 'd' && !number || !text && !number {
		return fmt.Sprintf("fmt.Sprintf that writes a %s with %%%c", name, verb)
	}
	return ""
}

// textArguments returns the arguments of a call of fmt.Sprintf in order. An
// argument is nil if it is an interface before the call.
func textArguments(c *ssa.Call) ([]ssa.Value, bool) {
	if nilConstant(c.Call.Args[1]) {
		return nil, true
	}
	if parts, _ := errorfParts(c); parts == nil {
		return nil, false
	}
	array := c.Call.Args[1].(*ssa.Slice).X.(*ssa.Alloc)
	args := make([]ssa.Value, derefType(array.Type()).Underlying().(*types.Array).Len())
	for _, ref := range *array.Referrers() {
		cell, ok := ref.(*ssa.IndexAddr)
		if !ok {
			continue
		}
		at, ok := cell.Index.(*ssa.Const)
		if !ok {
			return nil, false
		}
		if box, ok := (*cell.Referrers())[0].(*ssa.Store).Val.(*ssa.MakeInterface); ok {
			args[at.Int64()] = box.X
		}
	}
	return args, true
}

// textCall returns the call of fmt.Sprintf that inst prepares or is, if the
// model needs the text.
func (l *lowering) textCall(inst ssa.Instruction) *ssa.Call {
	if l.errorf == nil {
		l.errorf = l.errorfCalls(l.f, l.resolve)
	}
	c := l.errorf.parts[inst]
	if c == nil {
		c, _ = inst.(*ssa.Call)
	}
	if c == nil || !textConstructor(c.Call.StaticCallee()) || l.messageOnly(c) {
		return nil
	}
	return c
}

// formattedText lowers an instruction of a call of fmt.Sprintf whose text the
// model needs.
func (l *lowering) formattedText(env bindings, inst ssa.Instruction) (bool, error) {
	c := l.textCall(inst)
	if c == nil {
		return false, nil
	}
	parts, problem := l.textParts(c)
	if problem != "" {
		err := l.fail(inst, problem)
		err.message, err.feature = problem, FeatureCall
		return false, err
	}
	if inst != ssa.Instruction(c) {
		return true, nil
	}
	var text *Expr
	for _, p := range parts {
		e := &Expr{Op: "const", Type: "string", Value: hex.EncodeToString([]byte(p.literal))}
		if p.arg != nil {
			if e = l.value(env, p.arg); e == nil {
				return false, l.fail(c, "unresolved argument")
			}
			if e.Type != "string" {
				e = &Expr{Op: decimalText, Type: "string", Args: []*Expr{e}}
			}
		}
		if text == nil {
			text = e
		} else {
			text = &Expr{Op: "concat", Type: "string", Args: []*Expr{text, e}}
		}
	}
	if text == nil {
		text = &Expr{Op: "const", Type: "string"}
	}
	env[c] = text
	l.p.Erased |= erasedFormat
	return true, nil
}

// decimalTerm renders the number that decimalText writes as an integer.
func (v *view) decimalTerm(e *Expr) string {
	x := e.Args[0]
	if goInteger(x.Type, v.p.Bits).signed {
		return par("Vergo.decimal " + v.term(x))
	}
	return par("Vergo.decimal " + par(par(v.natTerm(x)+" : Nat")+" : Int"))
}

func (v *view) quotedDecimal(e *Expr) string {
	x := e.Args[0]
	f := "Vergo.decimal"
	if !goInteger(x.Type, v.p.Bits).signed {
		f = fmt.Sprintf("(fun n : BitVec %d => Vergo.decimal (n.toNat : Int))", v.width(x.Type))
	}
	return par(".unary " + f + " " + v.expression(x))
}

// decimalDigits is the evaluator's version of decimalText.
func decimalDigits(t string, bits int, word uint64) []uint64 {
	text := strconv.FormatUint(word, 10)
	if goInteger(t, bits).signed {
		text = strconv.FormatInt(int64(word), 10)
	}
	out := make([]uint64, len(text))
	for i := range text {
		out[i] = uint64(text[i])
	}
	return out
}

func (p *Program) writesNumbers() bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == decimalText })
}

// FormattedText is what Vergo assumes about fmt.Sprintf. Reports also name each
// function that relies on it.
const FormattedText = "fmt.Sprintf returns the format with every %s, %d and %v replaced by its argument: a string as it is, and a whole number in decimal digits, with a minus sign in front if it is negative."

func formatAssumption(path string) string {
	return path + " uses the text of fmt.Sprintf. Vergo assumes that " + FormattedText
}

// hasText reports whether inst belongs to a call of fmt.Sprintf that makes a
// text with a model.
func (l *lowering) hasText(inst ssa.Instruction) bool {
	c := l.textCall(inst)
	if c == nil {
		return false
	}
	_, problem := l.textParts(c)
	return problem == ""
}
