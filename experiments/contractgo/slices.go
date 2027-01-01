package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strings"
)

const zero = "(_ bv0 64)"

func is(t types.Type, k types.BasicKind) bool { return t != nil && types.Identical(t, types.Typ[k]) }
func numeric(t types.Type) bool {
	return is(t, types.Uint64) || is(t, types.Int) || is(t, types.Uint8) || is(t, types.Uint16) || is(t, types.Uint32)
}
func slice(t types.Type) bool { s, ok := t.(*types.Slice); return ok && numeric(s.Elem()) }
func narrow(t types.Type, v string) string {
	if is(t, types.Uint16) {
		return "((_ zero_extend 48) ((_ extract 15 0) " + v + "))"
	}
	if is(t, types.Uint32) {
		return "((_ zero_extend 32) ((_ extract 31 0) " + v + "))"
	}
	if is(t, types.Uint8) {
		return "((_ zero_extend 56) ((_ extract 7 0) " + v + "))"
	}
	return v
}
func literal(e ast.Expr) (string, bool) {
	v := info.Types[e].Value
	if v == nil {
		return "", false
	}
	if v.Kind() == constant.Bool {
		return v.ExactString(), true
	}
	if v.Kind() != constant.Int || (!numeric(info.TypeOf(e)) && !is(info.TypeOf(e), types.UntypedInt)) {
		fail(e, "unsupported constant")
	}
	u, ok := constant.Uint64Val(v)
	if !ok {
		i, ok := constant.Int64Val(v)
		if !ok {
			fail(e, "constant width")
		}
		u = uint64(i)
	}
	return fmt.Sprintf("(_ bv%d 64)", u), true
}

// Descriptors are immutable. Sub-slices retain the backing array and offset.
// Distinct input arrays may have identical contents. There are no stores.
type view struct{ array, offset, length, capacity string }

var views = map[string]view{}

func (s view) bind() string { k := fmt.Sprintf("view%d", len(views)); views[k] = s; return k }
func (s view) load(i string, t types.Type) string {
	return narrow(t, "(select "+s.array+" (bvadd "+s.offset+" "+i+"))")
}
func (p *proof) input(n string, t types.Type) string {
	if !slice(t) {
		v := p.fresh()
		p.labels[v] = n
		return narrow(t, v)
	}
	l, c := p.fresh(), p.fresh()
	p.labels[l] = "len(" + n + ")"
	p.labels[c] = "cap(" + n + ")"
	p.facts = append(p.facts, "(bvule "+l+" "+c+")", "(bvsge "+c+" "+zero+")")
	a := fmt.Sprint("a", len(p.arrays))
	p.arrays = append(p.arrays, a)
	return view{a, zero, l, c}.bind()
}
func (p *proof) descriptor(e ast.Expr, m env, spec bool) view {
	if !slice(info.TypeOf(e)) {
		fail(e, "expected read-only numeric slice")
	}
	v := p.expr(e, m, spec)
	s, ok := views[v]
	if !ok {
		fail(e, "missing slice descriptor")
	}
	return s
}
func (p *proof) reslice(x *ast.SliceExpr, m env, spec bool) string {
	s := p.descriptor(x.X, m, spec)
	bound := func(e ast.Expr, d string) string {
		if e == nil {
			return d
		}
		return p.expr(e, m, spec)
	}
	l := bound(x.Low, zero)
	h := bound(x.High, s.length)
	c := bound(x.Max, s.capacity)
	p.prove(x, fmt.Sprintf("(and (bvule %s %s) (bvule %s %s) (bvule %s %s))", l, h, h, c, c, s.capacity), "slice bounds")
	return view{s.array, "(bvadd " + s.offset + " " + l + ")", "(bvsub " + h + " " + l + ")", "(bvsub " + c + " " + l + ")"}.bind()
}
func (p *proof) operation(x *ast.BinaryExpr, a, b, op string) string {
	signed := is(info.TypeOf(x.X), types.Int)
	if signed {
		op = strings.Replace(op, "bvu", "bvs", 1)
	}
	switch x.Op {
	case token.QUO, token.REM:
		p.prove(x, "(distinct "+b+" "+zero+")", "nonzero divisor")
	case token.SHL, token.SHR:
		if is(info.TypeOf(x.Y), types.Int) {
			p.prove(x, "(bvsge "+b+" "+zero+")", "nonnegative shift")
		}
		if signed && x.Op == token.SHR {
			op = "bvashr"
		}
	}
	return narrow(info.TypeOf(x), "("+op+" "+a+" "+b+")")
}
func (p *proof) builtin(x *ast.CallExpr, m env, spec bool) (string, bool) {
	id, ok := x.Fun.(*ast.Ident)
	if !ok {
		return "", false
	}
	switch info.Uses[id].(type) {
	case *types.TypeName:
		if len(x.Args) == 1 && numeric(info.TypeOf(x)) && numeric(info.TypeOf(x.Args[0])) {
			return narrow(info.TypeOf(x), p.expr(x.Args[0], m, spec)), true
		}
	case *types.Builtin:
		switch id.Name {
		case "len", "cap":
			s := p.descriptor(x.Args[0], m, spec)
			if id.Name == "len" {
				return s.length, true
			}
			return s.capacity, true
		case "min", "max":
			if len(x.Args) != 2 || !numeric(info.TypeOf(x)) {
				fail(x, "binary integer min/max only")
			}
			a := p.expr(x.Args[0], m, spec)
			b := p.expr(x.Args[1], m, spec)
			op := "bvult"
			if is(info.TypeOf(x), types.Int) {
				op = "bvslt"
			}
			if id.Name == "max" {
				a, b = b, a
			}
			return fmt.Sprintf("(ite (%s %s %s) %s %s)", op, a, b, a, b), true
		}
	}
	return "", false
}
