package core

import (
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"path/filepath"
	"regexp"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// plainReasons replace compiler terms in messages for people. The errors
// themselves keep the terms, which tests and the conformance suites name.
var plainReasons = []struct{ term, plain string }{
	{"unsupported live value at loop header", "a loop cannot keep a value of this type yet"},
	{"expected a direct scalar helper", "a function with a loop cannot make this call yet"},
	{"expected a direct collection access", "an element can only be read or written directly"},
	{"unsupported use of the address of a local struct", "unsupported use of a pointer to a local struct"},
	{"unsupported use of the address of a local variable", "unsupported use of a pointer to a local variable"},
	{"unsupported loop call boundary", loopsAndCalls},
	{"unsupported SSA instruction", "unsupported operation"},
	{"incompatible scalar or snapshot helper effects", "a function with a loop makes a call that is not supported there yet, for example because the called function can panic"},
	{"expected scalar helper arguments after an optional read-only input", "a function with a loop cannot make this call yet"},
	{"expected one helper exit", loopsAndCalls},
	{"expected one loop call in step", loopsAndCalls},
	{"expected one loop call whose result is used", loopsAndCalls},
	{"incompatible shared budget", loopsAndCalls},
}

const loopsAndCalls = "Vergo cannot follow this combination of loops and calls yet"

// calleeNumber is the position of a function in the model's list.
var calleeNumber = regexp.MustCompile(`callee \d+: `)

func plainReason(msg string) string {
	msg = calleeNumber.ReplaceAllString(msg, "")
	for _, r := range plainReasons {
		if before, after, ok := strings.Cut(msg, r.term); ok {
			return before + r.plain + after
		}
	}
	return msg
}

// explainBlocker turns the error for the function called name into the issue
// to report. An error about a callee leads down to the reason that the last
// one cannot be modeled.
func explainBlocker(dir, name string, err error, code string, declaration *Location) DiscoveryIssue {
	issue := DiscoveryIssue{Code: code, Location: declaration, Feature: messageFeature(err.Error())}
	msg := err.Error()
	for _, own := range []string{name, name[strings.LastIndexByte(name, '.')+1:]} {
		msg = strings.TrimPrefix(msg, own+": ")
	}
	issue.Message = plainReason(msg)
	var op *instructionError
	if !errors.As(err, &op) {
		return issue
	}
	issue.Code, issue.Message = op.code, plainReason(op.message)
	issue.Feature = op.feature
	if issue.Feature == "" {
		issue.Feature = messageFeature(op.message)
	}
	if at := discoveryLocation(dir, op.position, "instruction"); at != nil {
		issue.Location = at
	}

	var calls []*instructionError
	cause := err
	for call, next := calleeError(cause); call != nil; call, next = calleeError(cause) {
		calls, cause = append(calls, call), next
	}
	if len(calls) == 0 {
		return issue
	}
	reason, at := cause.Error(), calls[len(calls)-1].position
	if errors.As(cause, &op) {
		reason, at = op.message, op.position
	} else if function, rest, ok := strings.Cut(reason, ": "); ok && !strings.Contains(function, " ") {
		reason = rest // the last call already names the function
	}
	// Below the last call in the module itself, the names mean little to its
	// author.
	for len(calls) > 1 && !inside(dir, calls[len(calls)-1].position) {
		calls = calls[:len(calls)-1]
	}
	last := calls[len(calls)-1]
	switch len(calls) {
	case 1:
	case 2:
		issue.Message += ", which calls " + strings.TrimPrefix(last.message, "unsupported callee: ")
	default:
		issue.Message += ", which leads to " + strings.TrimPrefix(last.message, "unsupported callee: ")
	}
	issue.Message += ": " + plainReason(reason)
	if at.Filename != "" && at != calls[0].position {
		file := relativePath(dir, at.Filename)
		if !inside(dir, at) {
			file = filepath.Base(at.Filename)
		}
		issue.Message += fmt.Sprintf(" (%s:%d)", file, at.Line)
	}
	return issue
}

func inside(dir string, at token.Position) bool {
	rel, err := filepath.Rel(dir, at.Filename)
	return err == nil && filepath.IsLocal(rel)
}

// calleeError splits an error about a call into the call and the reason that
// its function cannot be modeled.
func calleeError(err error) (call *instructionError, cause error) {
	for ; err != nil; err = errors.Unwrap(err) {
		if joined, ok := err.(interface{ Unwrap() []error }); ok {
			if errs := joined.Unwrap(); len(errs) == 2 {
				if call, ok := errs[0].(*instructionError); ok && call.code == "unsupported_callee" {
					return call, errs[1]
				}
			}
			return nil, nil
		}
	}
	return nil, nil
}

// describe writes an instruction the way its source reads, as far as the SSA
// form still shows it. SSA's own names, such as t12, mean nothing to people.
func describe(i ssa.Instruction) string {
	switch i := i.(type) {
	case *ssa.Store:
		return describeValue(i.Addr, 0) + " = " + describeValue(i.Val, 0)
	case *ssa.MapUpdate:
		return fmt.Sprintf("%s[%s] = %s", describeValue(i.Map, 0), describeValue(i.Key, 0), describeValue(i.Value, 0))
	case *ssa.Send:
		return describeValue(i.Chan, 0) + " <- " + describeValue(i.X, 0)
	case *ssa.If:
		return "if " + describeValue(i.Cond, 0)
	case *ssa.Panic:
		return "panic(" + describeValue(i.X, 0) + ")"
	case *ssa.Return:
		return strings.TrimSpace("return " + describeAll(i.Results, 0))
	case *ssa.Go:
		return "go " + describeCall(&i.Call, i.Parent(), 0)
	case *ssa.Defer:
		return "defer " + describeCall(&i.Call, i.Parent(), 0)
	case *ssa.MakeInterface:
		return fmt.Sprintf("%s as %s", describeValue(i.X, 0), typeText(i.Type(), i.Parent()))
	case *ssa.ChangeInterface:
		return fmt.Sprintf("%s as %s", describeValue(i.X, 0), typeText(i.Type(), i.Parent()))
	case ssa.Value:
		return describeValue(i, 0)
	}
	return i.String()
}

func describeAll(values []ssa.Value, depth int) string {
	parts := make([]string, len(values))
	for i, v := range values {
		parts[i] = describeValue(v, depth)
	}
	return strings.Join(parts, ", ")
}

func typeText(t types.Type, f *ssa.Function) string {
	return types.TypeString(t, func(p *types.Package) string {
		if f != nil && f.Pkg != nil && f.Pkg.Pkg == p {
			return ""
		}
		return p.Name()
	})
}

func describeCall(c *ssa.CallCommon, from *ssa.Function, depth int) string {
	args := c.Args
	var name string
	f := c.StaticCallee()
	switch {
	case isHole(f):
		return f.Name() + "()"
	case standText(f) != "":
		return standText(f)
	case c.IsInvoke():
		name = describeValue(c.Value, depth) + "." + c.Method.Name()
	case f != nil && f.Signature.Recv() != nil && len(args) != 0:
		name, args = describeValue(args[0], depth)+"."+f.Name(), args[1:]
	case standsFor(f) != "":
		name = standsFor(f)
	case f != nil && f.Parent() == nil && from != nil && from.Pkg != nil:
		name = f.RelString(from.Pkg.Pkg)
	default:
		name = describeValue(c.Value, depth)
	}
	return name + "(" + describeAll(args, depth) + ")"
}

// describeValue writes a value as an expression. Deeply nested parts and
// values without a source form show as "...".
func describeValue(v ssa.Value, depth int) string {
	const unknown = "..."
	if v == nil || depth > 4 {
		return unknown
	}
	depth++
	f := v.Parent()
	switch v := v.(type) {
	case *ssa.Const:
		switch {
		case v.Value == nil && types.IsInterface(v.Type()) || v.IsNil():
			return "nil"
		case v.Value == nil:
			return typeText(v.Type(), f) + "{}"
		case v.Value.Kind() == constant.String, v.Value.Kind() == constant.Float:
			return v.Value.String() // shortened if long, and 0.5 rather than 1/2
		}
		return v.Value.ExactString()
	case *ssa.Parameter, *ssa.FreeVar, *ssa.Builtin:
		return v.Name()
	case *ssa.Global:
		return v.Name()
	case *ssa.Function:
		if v.Parent() != nil {
			return "func literal"
		}
		return v.Name()
	case *ssa.MakeClosure:
		return "func literal"
	case *ssa.Alloc:
		return allocated(v, f)
	case *ssa.Phi:
		switch v.Comment {
		case "", "&&", "||":
			return "a value of type " + typeText(v.Type(), f)
		case "rangeindex", "rangeint.iter":
			return "the loop index"
		}
		return v.Comment
	case *ssa.Call:
		return describeCall(&v.Call, f, depth)
	case *ssa.Extract:
		if call, ok := v.Tuple.(*ssa.Call); ok {
			return fmt.Sprintf("result %d of %s", v.Index+1, describeCall(&call.Call, f, depth))
		}
		return describeValue(v.Tuple, depth)
	case *ssa.UnOp:
		if v.Op == token.MUL {
			switch v.X.(type) {
			case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Global, *ssa.Alloc, *ssa.FreeVar:
				return describeValue(v.X, depth)
			}
		}
		return v.Op.String() + describeValue(v.X, depth)
	case *ssa.BinOp:
		return fmt.Sprintf("%s %s %s", operand(v.X, depth), v.Op, operand(v.Y, depth))
	case *ssa.Convert:
		return typeText(v.Type(), f) + "(" + describeValue(v.X, depth) + ")"
	case *ssa.ChangeType:
		return describeValue(v.X, depth)
	case *ssa.MakeInterface:
		return describeValue(v.X, depth)
	case *ssa.ChangeInterface:
		return describeValue(v.X, depth)
	case *ssa.TypeAssert:
		return fmt.Sprintf("%s.(%s)", operand(v.X, depth), typeText(v.AssertedType, f))
	case *ssa.FieldAddr:
		return operand(v.X, depth) + "." + fieldName(v.X.Type(), v.Field)
	case *ssa.Field:
		return operand(v.X, depth) + "." + fieldName(v.X.Type(), v.Field)
	case *ssa.IndexAddr:
		return operand(v.X, depth) + "[" + describeValue(v.Index, depth) + "]"
	case *ssa.Index:
		return operand(v.X, depth) + "[" + describeValue(v.Index, depth) + "]"
	case *ssa.Lookup:
		return operand(v.X, depth) + "[" + describeValue(v.Index, depth) + "]"
	case *ssa.Slice:
		if a, ok := v.X.(*ssa.Alloc); ok && a.Comment == "slicelit" {
			return operand(v.X, depth)
		}
		part := func(x ssa.Value) string {
			if x == nil {
				return ""
			}
			return describeValue(x, depth)
		}
		text := operand(v.X, depth) + "[" + part(v.Low) + ":" + part(v.High)
		if v.Max != nil {
			text += ":" + part(v.Max)
		}
		return text + "]"
	case *ssa.MakeSlice:
		return fmt.Sprintf("make(%s, %s)", typeText(v.Type(), f), describeValue(v.Len, depth))
	case *ssa.MakeMap:
		return "make(" + typeText(v.Type(), f) + ")"
	case *ssa.MakeChan:
		return "make(" + typeText(v.Type(), f) + ")"
	case *ssa.Range:
		return "range " + describeValue(v.X, depth)
	case *ssa.Next:
		return describeValue(v.Iter, depth)
	}
	return unknown
}

// operand is describeValue with parentheses where Go needs them.
func operand(v ssa.Value, depth int) string {
	text := describeValue(v, depth)
	switch v := v.(type) {
	case *ssa.BinOp:
		return "(" + text + ")"
	case *ssa.Alloc:
		return strings.TrimPrefix(text, "&")
	case *ssa.UnOp:
		if v.Op != token.MUL {
			return "(" + text + ")"
		}
	}
	return text
}

// allocated names a variable, or the literal or new call that made a value.
func allocated(v *ssa.Alloc, f *ssa.Function) string {
	t := typeText(v.Type().Underlying().(*types.Pointer).Elem(), f)
	switch v.Comment {
	case "complit":
		return "&" + t + "{...}"
	case "slicelit", "varargs", "makeslice":
		return "[]" + strings.TrimLeft(t, "[]0123456789") + "{...}"
	case "new":
		return "new(" + t + ")"
	case "":
		return "a new " + t
	}
	return v.Comment
}

func fieldName(t types.Type, index int) string {
	if s, ok := derefType(t).Underlying().(*types.Struct); ok && index < s.NumFields() {
		return s.Field(index).Name()
	}
	return "..."
}
