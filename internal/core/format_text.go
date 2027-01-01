package core

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/constant"
	"go/types"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// decimalText is the text that fmt.Sprintf writes for a whole number. fmt finds
// out the types of its arguments while it runs, so its source has no model, and
// Vergo trusts the result: the format with each %s, %d and %v replaced by the
// text or by the digits of its argument. Reports name this assumption, and the
// tests compare it with real Go.
const decimalText = "decimal"

// paddedText is a decimalText that has at least ID characters. Value says what
// fills it up.
const paddedText = "padded"

// paddings has the definition in Padded.lean for each flag in front of a width.
var paddings = map[string]string{"0": "Vergo.zeroPadded", " ": "Vergo.spacePadded", "-": "Vergo.spaceFilled"}

const maxPadding = 100

var numberWidth = regexp.MustCompile(`^[-0]?[1-9][0-9]*`)

// textPart is a constant part of a formatted text, or one of its arguments.
type textPart struct {
	literal string
	arg     ssa.Value
	padding string // a key of paddings, or empty
	width   int
	verb    byte // for an error
}

// textParts returns the parts of the text that a call of fmt.Sprintf makes, or
// explains why it has no model.
func (l *lowering) textParts(c *ssa.Call) (parts []textPart, problem error) {
	format, ok := c.Call.Args[0].(*ssa.Const)
	if !ok || format.Value == nil || format.Value.Kind() != constant.String {
		return nil, errors.New("fmt.Sprintf with a format that is not a constant")
	}
	args, ok := textArguments(c)
	if !ok {
		return nil, errors.New("fmt.Sprintf with a slice of arguments")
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
		next := textPart{}
		if found := numberWidth.FindString(after); found != "" {
			next.padding, after = " ", after[len(found):]
			if paddings[found[:1]] != "" {
				next.padding, found = found[:1], found[1:]
			}
			next.width, _ = strconv.Atoi(found)
			if !strings.HasPrefix(after, "d") || next.width < 1 || next.width > maxPadding {
				return nil, errors.New("fmt.Sprintf with a width for a verb other than %d, or above 100")
			}
		}
		wraps := errorConstructor(c.Call.StaticCallee()) && strings.HasPrefix(after, "w") && len(args) != 0 && args[0] != nil && isError(args[0].Type())
		if after == "" || !strings.ContainsRune("sdv", rune(after[0])) && !wraps {
			return nil, errors.New("fmt.Sprintf with a verb other than %s, %d and %v")
		}
		if len(args) == 0 {
			return nil, errors.New("fmt.Sprintf whose verbs do not match its arguments")
		}
		if args[0] != nil && isError(args[0].Type()) && l.errorTexts() && after[0] != 'd' && next.width == 0 {
			next.arg, next.verb = args[0], after[0]
			parts, args, rest = append(parts, next), args[1:], after[1:]
			continue
		}
		if args[0] != nil && isError(args[0].Type()) {
			return nil, refusal{errors.New("fmt.Sprintf that writes the " + noMessage), errMessage}
		}
		if args[0] == nil {
			return nil, errors.New("fmt.Sprintf that writes an interface, such as an error")
		}
		if problem := l.verbProblem(after[0], l.resolve(args[0].Type())); problem != "" {
			return nil, errors.New(problem)
		}
		next.arg = args[0]
		parts, args, rest = append(parts, next), args[1:], after[1:]
	}
	if len(args) != 0 {
		return nil, errors.New("fmt.Sprintf whose verbs do not match its arguments")
	}
	return parts, nil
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

// textArguments returns the arguments of a call of fmt.Sprintf or fmt.Errorf in
// order. An argument is nil if it is an interface other than error before the call.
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
		switch v := (*cell.Referrers())[0].(*ssa.Store).Val.(type) {
		case *ssa.MakeInterface:
			args[at.Int64()] = v.X
		case *ssa.ChangeInterface:
			args[at.Int64()] = v.X // an error, see errorfParts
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
	if problem != nil {
		err := l.fail(inst, problem.Error()).because(problem)
		err.message, err.feature = problem.Error(), FeatureCall
		return false, err
	}
	if inst != ssa.Instruction(c) {
		return true, nil
	}
	text, err := l.joinedParts(env, c, parts)
	if err != nil {
		return false, err
	}
	env[c] = text
	l.p.Erased |= erasedFormat
	return true, nil
}

// joinedParts is the text that parts make.
func (l *lowering) joinedParts(env bindings, c *ssa.Call, parts []textPart) (*Expr, error) {
	var text *Expr
	for _, p := range parts {
		e := &Expr{Op: "const", Type: "string", Value: hex.EncodeToString([]byte(p.literal))}
		if p.arg != nil {
			if e = l.value(env, p.arg); e == nil {
				return nil, l.unresolvedArgument(c)
			}
			if p.verb != 0 {
				if e = l.errorText(e, p.verb); e == nil {
					return nil, l.errorFail(c, formatter(c)+" that writes an error whose message is not modeled").because(errUnmodeled)
				}
				l.p.Erased |= erasedErrorText
			} else if e.Type != "string" {
				e = &Expr{Op: decimalText, Type: "string", Args: []*Expr{e}}
				if p.width != 0 {
					e.Op, e.Value, e.ID = paddedText, p.padding, p.width
					l.p.Erased |= erasedPadding
				}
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
	return text, nil
}

// numberText is the Lean function from an integer to its text.
func numberText(e *Expr) string {
	if e.Op == paddedText {
		return fmt.Sprintf("%s %d", paddings[e.Value], e.ID)
	}
	return "Vergo.decimal"
}

// decimalTerm renders the number that decimalText writes as an integer.
func (v *view) decimalTerm(e *Expr) string {
	x := e.Args[0]
	f := numberText(e)
	if goInteger(x.Type, v.p.Bits).signed {
		return par(f + " " + v.term(x))
	}
	return par(f + " " + par(par(v.natTerm(x)+" : Nat")+" : Int"))
}

func (v *view) quotedDecimal(e *Expr) string {
	x := e.Args[0]
	f := numberText(e)
	if e.Op == paddedText {
		f = par(f)
	}
	if !goInteger(x.Type, v.p.Bits).signed {
		f = fmt.Sprintf("(fun n : BitVec %d => %s (n.toNat : Int))", v.width(x.Type), numberText(e))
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

// padded is the evaluator's version of paddedText for the digits of a number.
func padded(digits []uint64, padding string, width int) []uint64 {
	fill := slices.Repeat([]uint64{' '}, max(0, width-len(digits)))
	switch padding {
	case "-":
		return append(digits, fill...)
	case "0":
		for i := range fill {
			fill[i] = '0'
		}
		sign := 0
		if digits[0] == '-' {
			sign = 1
		}
		return slices.Concat(digits[:sign], fill, digits[sign:])
	}
	return append(fill, digits...)
}

func (p *Program) writesNumbers() bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == decimalText || e.Op == paddedText })
}

// FormattedText is what Vergo assumes about fmt.Sprintf. Reports also name each
// function that relies on it.
const FormattedText = "fmt.Sprintf returns the format with every %s, %d and %v replaced by its argument: a string as it is, and a whole number in decimal digits, with a minus sign in front if it is negative."

// PaddedText is what Vergo also assumes if a number has a width.
const PaddedText = "fmt.Sprintf writes a whole number with a width, such as %04d, %4d or %-4d, with at least that many characters: %04d puts zeros between the sign and the digits, %4d puts spaces in front, and %-4d puts spaces behind."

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
	return problem == nil
}
