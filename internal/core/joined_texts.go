package core

import (
	"slices"
	"strconv"
	"strings"
)

// A TextLength is the least length of a text that a program joins on every run:
// some constant bytes and some strings in its inputs.
type TextLength struct {
	Bytes int
	Texts []TextInput
}

// TextInput is a string in an input, reached through the fields of structs.
type TextInput struct {
	Input  int
	Fields []int
}

func (t TextInput) compare(o TextInput) int {
	if t.Input != o.Input {
		return t.Input - o.Input
	}
	return slices.Compare(t.Fields, o.Fields)
}

// JoinedTexts returns the lengths of the texts that every run of p joins before
// it can panic, return or take a branch. Go cannot make a text that is longer
// than an int can count, which the "string_allocation" assumption says. So a
// rule need not hold for inputs with which one of these texts is too long.
//
// It leaves out what it cannot follow. A length can then be too small and a text
// can be missing, but no length is larger than that of the text in Go.
func (p *Program) JoinedTexts() []TextLength {
	f := &textFinder{steps: 10000, total: map[*Program]bool{}}
	args := make([]textValue, len(p.Inputs))
	for i, t := range p.Inputs {
		args[i] = p.inputTexts(t, TextInput{Input: i}, 0)
	}
	f.run(p, args)
	if f.steps <= 0 {
		return nil
	}
	var out []TextLength
	for i, t := range f.found {
		if t.Bytes == 0 && len(t.Texts) < 2 {
			continue // An input fits already.
		}
		if !slices.ContainsFunc(f.found[:i], t.within) && !slices.ContainsFunc(f.found[i+1:], func(o TextLength) bool { return t.within(o) && !o.within(t) }) {
			out = append(out, t)
		}
	}
	return out[:min(len(out), 8)]
}

// within reports whether o has everything that t has.
func (t TextLength) within(o TextLength) bool {
	if t.Bytes > o.Bytes {
		return false
	}
	rest := o.Texts
	for _, x := range t.Texts {
		i := slices.IndexFunc(rest, func(y TextInput) bool { return x.compare(y) == 0 })
		if i < 0 {
			return false
		}
		rest = rest[i+1:] // Both are sorted.
	}
	return true
}

// A textValue describes a string, or a struct or several results with strings.
// The zero value describes one that is not known.
type textValue struct {
	length TextLength
	fields []textValue
}

func (p *Program) inputTexts(t string, at TextInput, depth int) textValue {
	if t == "string" {
		return textValue{length: TextLength{Texts: []TextInput{at}}}
	}
	r, ok := p.Records[t]
	if !ok || r.Pointer || depth > 4 {
		return textValue{}
	}
	v := textValue{fields: make([]textValue, len(r.Fields))}
	for i, f := range r.Fields {
		v.fields[i] = p.inputTexts(f.Type, TextInput{at.Input, append(slices.Clip(at.Fields), i)}, depth+1)
	}
	return v
}

type textFinder struct {
	steps int
	total map[*Program]bool
	found []TextLength
}

// returns reports whether p always returns from its first node.
func (f *textFinder) returns(p *Program) bool {
	if known, ok := f.total[p]; ok {
		return known
	}
	f.total[p] = false
	n := p.Entry
	ok := p.Step == nil && len(p.Blocks) == 0 && !p.Recursive && n != nil && n.Kind == "return" &&
		!slices.ContainsFunc(n.Checks, func(e *Expr) bool { return e.Op != "call" || e.ID < 0 || !f.returns(p.callee(e.ID)) })
	f.total[p] = ok
	return ok
}

// run follows the first node of p, up to a step that can panic. It returns the
// results if p always returns from that node.
func (f *textFinder) run(p *Program, args []textValue) textValue {
	n := p.Entry
	if n == nil || len(args) != len(p.Inputs) {
		return textValue{}
	}
	for _, e := range n.Checks {
		if e.Op != "call" || e.ID < 0 {
			return textValue{}
		}
		f.eval(p, e, args)
		if !f.returns(p.callee(e.ID)) {
			return textValue{}
		}
	}
	if n.Cond != nil {
		f.eval(p, n.Cond, args)
	}
	if n.Kind != "return" {
		return textValue{}
	}
	out := make([]textValue, len(n.Values))
	for i, e := range n.Values {
		out[i] = f.eval(p, e, args)
	}
	if !f.returns(p) {
		return textValue{}
	}
	if len(out) == 1 {
		return out[0]
	}
	return textValue{fields: out}
}

// eval describes e, which p computes on every run that gets this far.
func (f *textFinder) eval(p *Program, e *Expr, args []textValue) textValue {
	f.steps--
	if f.steps <= 0 || e == nil {
		return textValue{}
	}
	var in []textValue
	switch e.Op {
	case "arg":
		if e.ID < len(args) {
			return args[e.ID]
		}
		return textValue{}
	case "const":
		if e.Type == "string" {
			return textValue{length: TextLength{Bytes: len(e.Value) / 2}}
		}
		return textValue{}
	case "concat", "call", "field", "extract", "struct", "len", "==", "!=", "<", "<=", ">", ">=", "!", "+", "-":
		// Go computes every operand of these.
		for _, a := range e.Args {
			in = append(in, f.eval(p, a, args))
		}
	default:
		return textValue{}
	}
	switch e.Op {
	case "concat":
		var t TextLength
		for _, v := range in {
			t.Bytes += v.length.Bytes
			t.Texts = append(t.Texts, v.length.Texts...)
		}
		slices.SortFunc(t.Texts, TextInput.compare)
		f.found = append(f.found, t)
		return textValue{length: t}
	case "call":
		if e.ID >= 0 {
			return f.run(p.callee(e.ID), in)
		}
	case "field", "extract":
		if len(in) == 1 && e.ID < len(in[0].fields) {
			return in[0].fields[e.ID]
		}
	case "struct":
		return textValue{fields: in}
	}
	return textValue{}
}

// String is for messages of tests.
func (t TextLength) String() string {
	out := []string{strconv.Itoa(t.Bytes)}
	for _, x := range t.Texts {
		s := "arg" + strconv.Itoa(x.Input)
		for _, i := range x.Fields {
			s += "." + strconv.Itoa(i)
		}
		out = append(out, s)
	}
	return strings.Join(out, "+")
}
