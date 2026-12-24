package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A floating-point value is modeled by the bits that Go stores. Copies, struct
// fields and bit casts keep them. Float.lean defines the comparisons. There is
// no arithmetic, because its results depend on rounding and, on some
// processors, on whether the compiler joins a product and a sum.

func floatWidth(t string) int {
	switch t {
	case "float32":
		return 32
	case "float64":
		return 64
	}
	return 0
}

func float(t string) bool { return floatWidth(t) != 0 }

// floatCarrier names the integer type with the same bits as t.
func floatCarrier(t string) string {
	switch t {
	case "float32", "uint32":
		return "uint32"
	case "float64", "uint64":
		return "uint64"
	}
	return ""
}

// usesFloats reports whether p or anything it calls handles a floating-point
// number. The whole graph then uses machine words, so that a call and its
// callee agree on them.
func (p *Program) usesFloats() bool {
	floats := func(t string) bool {
		if elem, ok := listElem(t); ok {
			t = elem
		}
		return float(t)
	}
	for _, ts := range [][]string{p.Inputs, p.Results, p.Slots} {
		if slices.ContainsFunc(ts, floats) {
			return true
		}
	}
	for _, r := range p.Records {
		if slices.ContainsFunc(r.Fields, func(f Field) bool { return floats(f.Type) }) {
			return true
		}
	}
	return visitExpressions(p, func(e *Expr) bool { return float(e.Type) }) || slices.ContainsFunc(p.Callees, (*Program).usesFloats)
}

// floatConstant rounds a constant the way the Go compiler does, to the nearest
// value and to an even last bit in a tie.
func floatConstant(t string, c constant.Value) *Expr {
	var bits uint64
	if t == "float32" {
		f, _ := constant.Float32Val(c)
		bits = uint64(math.Float32bits(f))
	} else {
		f, _ := constant.Float64Val(c)
		bits = math.Float64bits(f)
	}
	return &Expr{Op: "const", Type: t, Value: strconv.FormatUint(bits, 10)}
}

// floatText writes the number that a constant's bits mean.
func floatText(e *Expr) string {
	bits, _ := strconv.ParseUint(e.Value, 10, 64)
	return strconv.FormatFloat(floatValue(e.Type, bits), 'g', -1, floatWidth(e.Type))
}

// floatLiteral writes a constant as its bits, beside the number they mean.
func floatLiteral(e *Expr) string {
	return fmt.Sprintf("(%s /- %s -/ : BitVec %d)", e.Value, floatText(e), floatWidth(e.Type))
}

func floatValue(t string, bits uint64) float64 {
	if t == "float32" {
		return float64(math.Float32frombits(uint32(bits)))
	}
	return math.Float64frombits(bits)
}

func compareFloats(op, t string, a, b uint64) (uint64, error) {
	x, y := floatValue(t, a), floatValue(t, b) // Widening a float32 is exact.
	switch op {
	case "==":
		return boolWord(x == y), nil
	case "!=":
		return boolWord(x != y), nil
	case "<":
		return boolWord(x < y), nil
	case "<=":
		return boolWord(x <= y), nil
	case ">":
		return boolWord(x > y), nil
	case ">=":
		return boolWord(x >= y), nil
	}
	return 0, ErrInvalid
}

func leanFloat(t string) string {
	if t == "float32" {
		return "Vergo.Float32"
	}
	return "Vergo.Float64"
}

// floatRelation is the executable form of a comparison. A NaN makes x < y and
// y <= x both false, so only != can be written as a negation.
func floatRelation(e *Expr, x, y string) string {
	fn := leanFloat(e.Args[0].Type)
	switch e.Op {
	case "<":
		return fn + ".lt " + x + " " + y
	case "<=":
		return fn + ".le " + x + " " + y
	case ">":
		return fn + ".lt " + y + " " + x
	case ">=":
		return fn + ".le " + y + " " + x
	case "!=":
		return "¬ " + fn + ".eq " + x + " " + y
	}
	return fn + ".eq " + x + " " + y
}

// quoteFloatTest is the quoted form, chosen without floatRelation so that a
// mistake in either breaks the agreement proof.
func quoteFloatTest(e *Expr, a, b string) string {
	test, ok := map[string]string{
		"==": "%[1]s.eq %[2]s %[3]s", "!=": "¬ %[1]s.eq %[2]s %[3]s",
		"<": "%[1]s.lt %[2]s %[3]s", ">": "%[1]s.lt %[3]s %[2]s",
		"<=": "%[1]s.le %[2]s %[3]s", ">=": "%[1]s.le %[3]s %[2]s",
	}[e.Op]
	if !ok {
		return ""
	}
	return fmt.Sprintf(test, leanFloat(e.Args[0].Type), a, b)
}

// floatProblem says why an operator on floating-point numbers has no model.
func (l *lowering) floatProblem(v *ssa.BinOp) string {
	t := l.resolve(v.X.Type())
	switch v.Op {
	case token.EQL, token.NEQ:
		if _, basic := t.Underlying().(*types.Basic); !basic && holdsFloat(t) {
			return "comparison of values that contain floating-point numbers"
		}
	case token.ADD, token.SUB, token.MUL, token.QUO:
		if float(l.typ(t)) {
			return "floating-point arithmetic"
		}
	}
	return ""
}

func holdsFloat(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsFloat != 0
	case *types.Array:
		return holdsFloat(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if holdsFloat(f.Type()) {
				return true
			}
		}
	}
	return false
}

// bitCast recognizes the four functions in package math that reinterpret a
// number and its bits. Their bodies go through unsafe.Pointer. In the model
// the number is its bits, so nothing about them has to be assumed.
func bitCast(f *ssa.Function) bool {
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != "math" || f.Pkg.Func(f.Name()) != f {
		return false
	}
	switch f.Name() {
	case "Float32bits", "Float32frombits", "Float64bits", "Float64frombits":
		return true
	}
	return false
}

func (l *lowering) floatBits(env bindings, c *ssa.Call) *Expr {
	if !bitCast(c.Call.StaticCallee()) {
		return nil
	}
	x := l.value(env, c.Call.Args[0])
	if x == nil {
		return nil
	}
	return &Expr{Op: "float-bits", Type: l.typ(c.Type()), Args: []*Expr{x}}
}
