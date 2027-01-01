package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"os/exec"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A floating-point value is modeled by the bits that Go stores. Copies, struct
// fields and bit casts keep them. Float.lean defines the comparisons and
// FloatArith.lean the four operations.

// The Go specification names the IEEE 754 formats but not how results round.
// checkProducts rejects what a processor may round differently.
const floatRoundingAssumption = "Go rounds the result of each floating-point +, -, *, / and conversion to the nearest value, and to an even last bit in a tie. When a result is NaN, Vergo does not say which NaN."

const floatRangeAssumption = "Go converts a floating-point number that an integer type cannot hold, such as a NaN, to some value of that type. The model panics there, although Go does not, so a result without a panic never depends on that value."

var floatOps = map[token.Token]string{token.ADD: "float-add", token.SUB: "float-sub", token.MUL: "float-mul", token.QUO: "float-div"}

// quoteFloatOp names the quoted form, apart from the executable one.
var quoteFloatOp = map[string]string{"float-add": ".add", "float-sub": ".sub", "float-mul": ".mul", "float-div": ".div", "float-min": ".min", "float-max": ".max"}

func floatArithmetic(e *Expr) bool {
	switch e.Op {
	case "float-add", "float-sub", "float-mul", "float-div":
		return true
	}
	return false
}

// floatOrders reports Go's builtin min and max on floating-point numbers, which
// FloatOrder.lean defines. They do not round.
func floatOrders(op string) bool { return op == "float-min" || op == "float-max" }

func (p *Program) floatOp(match func(*Expr) bool) bool {
	return visitExpressions(p, match) || slices.ContainsFunc(p.Callees, func(q *Program) bool { return q.floatOp(match) })
}

// floatConversion reports a conversion to a floating-point type, which rounds.
func floatConversion(e *Expr) bool { return e.Op == "convert" && float(e.Type) }

func (p *Program) roundsFloats() bool {
	return p.floatOp(func(e *Expr) bool { return floatArithmetic(e) || floatConversion(e) })
}

func (p *Program) calculatesFloats() bool {
	return p.roundsFloats() || p.truncatesFloats() || p.floatOp(func(e *Expr) bool { return wholeOp(e.Op) })
}

// wholeOps are the functions of package math that return a whole number, as a
// floating-point number, and their names in FloatArith.lean.
//
// For Round, stdlib/math/round.lean proves that the source of Go's math.Round
// returns the same as the definition, which TestRoundSource checks. A NaN needs
// the definition: the source reads the bits of its argument. On some processors the
// compiler uses an instruction in place of the source, as it does for functions
// of math/bits, and Vergo relies on the compiler there. Go writes the other three
// in assembly, so Vergo assumes that they do what their documentation says.
var wholeOps = map[string]string{"float-floor": "floor", "float-ceil": "ceil", "float-trunc": "trunc", "float-round": "round"}

func wholeOp(op string) bool { return wholeOps[op] != "" }

const wholeNumberAssumption = "math.Floor, math.Ceil and math.Trunc return the whole numbers that their documentation describes. Vergo did not translate them, because Go writes them in assembly for most processors. Separate proofs cover Go's own code for the others, not the assembly itself."

// trustsWholeNumbers reports whether p uses a function that Go writes in assembly.
func (p *Program) trustsWholeNumbers() bool {
	return p.floatOp(func(e *Expr) bool { return wholeOp(e.Op) && e.Op != "float-round" })
}

// wholeNumber runs the operation on the host. A NaN keeps its bits, as in the
// model. What Go returns for a NaN can have other bits, see readsUnknownBits.
func wholeNumber(op string, x uint64) uint64 {
	f := math.Float64frombits(x)
	switch {
	case f != f:
		return x
	case op == "float-floor":
		f = math.Floor(f)
	case op == "float-ceil":
		f = math.Ceil(f)
	case op == "float-trunc":
		f = math.Trunc(f)
	default:
		f = math.Round(f)
	}
	return math.Float64bits(f)
}

// convertsToFloat reports whether Vergo models a conversion from src to dst. On
// 32-bit processors Go converts a 64-bit integer to float32 with code of its
// own, which does not always find the nearest number.
func convertsToFloat(src, dst string, bits int) bool {
	if !float(dst) || src == dst {
		return false
	}
	width := goInteger(src, bits).width
	return float(src) || width != 0 && !(width == 64 && dst == "float32" && bits == 32)
}

// convertFloat converts on the host. A signed integer is extended to 64 bits.
func convertFloat(src, dst string, x uint64, signed bool) uint64 {
	if dst == "float64" {
		switch {
		case float(src):
			return math.Float64bits(oneNaN(float64(math.Float32frombits(uint32(x))), math.NaN()))
		case signed:
			return math.Float64bits(float64(int64(x)))
		}
		return math.Float64bits(float64(x))
	}
	y := float32(x)
	switch {
	case float(src):
		y = float32(math.Float64frombits(x))
	case signed:
		y = float32(int64(x))
	}
	return uint64(math.Float32bits(oneNaN(y, math.Float32frombits(0x7fc00000))))
}

// floatConvertTerm is the executable form of a conversion. x has the type lean.
func floatConvertTerm(e *Expr, x, lean string) string {
	src := e.Args[0].Type
	switch {
	case float(src):
		return "(" + leanFloat(e.Type) + ".ofFloat" + strconv.Itoa(floatWidth(src)) + " " + x + ")"
	case lean == "Int":
		return "(" + leanFloat(e.Type) + ".ofInt " + x + ")"
	}
	return "(" + leanFloat(e.Type) + ".ofInt (" + x + ".toNat : Int))"
}

// quoteFloatConvert names the quoted form, chosen from the two Go types.
func quoteFloatConvert(e *Expr, lean string) string {
	fn := map[[2]string]string{
		{"float32", "float64"}: "Vergo.Float64.ofFloat32", {"float64", "float32"}: "Vergo.Float32.ofFloat64",
	}[[2]string{e.Args[0].Type, e.Type}]
	if fn != "" {
		return fn
	}
	fn = map[string]string{"float32": "Vergo.Float32.ofInt", "float64": "Vergo.Float64.ofInt"}[e.Type]
	if strings.HasPrefix(lean, "BitVec ") {
		return fmt.Sprintf("(fun a : %s => %s (Int.ofNat a.toNat))", lean, fn)
	}
	return fn
}

// truncates reports whether Vergo models a conversion from src to dst that drops
// the fraction.
func truncates(src, dst string, bits int) bool {
	return float(src) && goInteger(dst, bits).width != 0
}

func (p *Program) truncatesFloats() bool {
	return p.floatOp(func(e *Expr) bool { return e.Op == "truncate" })
}

// truncateFloat drops the fraction of x and reports whether an integer of type
// d can hold the rest. The two limits are powers of two, so they are exact.
func truncateFloat(src string, x uint64, d integerDomain) (uint64, error) {
	f := math.Trunc(floatValue(src, x))
	lo, hi := 0.0, math.Ldexp(1, d.width)
	if d.signed {
		lo, hi = -math.Ldexp(1, d.width-1), math.Ldexp(1, d.width-1)
	}
	switch {
	case !(lo <= f && f < hi):
		return 0, ErrRange
	case f >= 1<<63:
		return uint64(f-1<<63) + 1<<63, nil
	case f < 0:
		return uint64(int64(f)), nil
	}
	return uint64(f), nil
}

// truncateGuard says that the integer type of e can hold the result.
func (v *view) truncateGuard(e *Expr, term func(*Expr) string) string {
	d := goInteger(e.Type, v.p.Bits)
	lo, hi := new(big.Int), new(big.Int).Lsh(big.NewInt(1), uint(d.width))
	if d.signed {
		hi.Rsh(hi, 1)
		lo.Neg(hi)
	}
	hi.Sub(hi, big.NewInt(1))
	return fmt.Sprintf("%s.Fits (%d) %d %s", leanFloat(e.Args[0].Type), lo, hi, term(e.Args[0]))
}

// readsUnknownBits reports a cast to an integer that could tell one NaN from
// another when Go and the model disagree on the NaN: the operand can be the
// result of arithmetic. A cast of an input, or of anything that a rule or a
// caller passed on without calculating, is exact in the model. inputs says which
// arguments of p are, and none are if it is nil.
//
// Two uses of an unknown NaN are harmless, because comparisons and arithmetic
// treat all NaNs alike: clearing the sign and casting back, as math.Abs does, and
// replacing it by another sign, as math.Copysign does.
func (p *Program) readsUnknownBits(inputs []bool) bool {
	if p.Recursive {
		inputs = nil // a call to itself can pass a result
	}
	seen := map[*Expr]bool{}
	calls, sorts := map[int][]bool{}, map[int]bool{}
	var visit func(*Expr) bool
	visit = func(e *Expr) bool {
		if e == nil || seen[e] {
			return false
		}
		seen[e] = true
		if readsBits(e) {
			return !p.exactBits(e.Args[0], inputs) || visit(e.Args[0])
		}
		if x, sign := replacesSign(e); x != nil {
			return visit(x) || visit(sign)
		}
		if e.Op == "call" && e.ID >= 0 && e.ID < len(p.Callees) {
			exact, known := calls[e.ID]
			if !known {
				exact = slices.Repeat([]bool{true}, len(p.Callees[e.ID].Inputs))
			}
			for i := range exact {
				exact[i] = exact[i] && len(e.Args) == len(exact) && p.exactBits(e.Args[i], inputs)
			}
			calls[e.ID] = exact
		}
		if e.Op == sortedList && e.ID >= 0 && e.ID < len(p.Callees) {
			sorts[e.ID] = true // it compares elements, which can be results
		}
		return slices.ContainsFunc(e.Args, visit)
	}
	if visitRoots(p, visit) {
		return true
	}
	for i, q := range p.Callees {
		// A loop can call a function in other ways than by an expression.
		exact := calls[i]
		if p.Step != nil || sorts[i] {
			exact = nil
		}
		if q.readsUnknownBits(exact) {
			return true
		}
	}
	return false
}

// readsBits reports a cast from a floating-point number to an integer.
func readsBits(e *Expr) bool {
	return e != nil && e.Op == "float-bits" && len(e.Args) == 1 && e.Args[0] != nil && float(e.Args[0].Type)
}

// replacesSign matches a number whose bits are those of x without the sign,
// which can be joined with a sign bit from elsewhere.
func replacesSign(e *Expr) (x, sign *Expr) {
	if e.Op != "float-bits" || len(e.Args) != 1 || e.Args[0] == nil || !float(e.Type) {
		return nil, nil
	}
	width := floatWidth(e.Type)
	mask := func(e *Expr, op string) bool {
		return e != nil && e.Op == op && len(e.Args) == 2 && e.Args[1] != nil &&
			e.Args[1].Op == "const" && e.Args[1].Value == strconv.FormatUint(uint64(1)<<(width-1), 10)
	}
	rest := e.Args[0]
	if rest.Op == "|" && len(rest.Args) == 2 && mask(rest.Args[1], "&") {
		rest, sign = rest.Args[0], rest.Args[1]
	}
	if !mask(rest, "&^") || !readsBits(rest.Args[0]) {
		return nil, nil
	}
	return rest.Args[0].Args[0], sign
}

// exactBits reports whether the model of e has the same bits as in Go, also for
// a NaN. inputs says which arguments of p have.
func (p *Program) exactBits(e *Expr, inputs []bool) bool {
	switch {
	case e == nil:
		return false
	case !float(e.Type):
		// Casts are checked on their own, so other numbers are exact. A struct or
		// a slice could hold a result.
		return goInteger(e.Type, p.Bits).width != 0 || e.Type == "bool"
	case e.Op == "const":
		return true
	case e.Op == "arg":
		return e.ID >= 0 && e.ID < len(inputs) && inputs[e.ID]
	case e.Op == "float-negate" && len(e.Args) == 1:
		return p.exactBits(e.Args[0], inputs)
	}
	return false
}

// calculateFloats runs the operation on the host. Go rounds in the same way on
// every platform when, as here, a product does not feed a sum.
func calculateFloats(op, t string, a, b uint64) uint64 {
	if t == "float32" {
		return uint64(math.Float32bits(oneNaN(calculate(op, math.Float32frombits(uint32(a)), math.Float32frombits(uint32(b))), math.Float32frombits(0x7fc00000))))
	}
	return math.Float64bits(oneNaN(calculate(op, math.Float64frombits(a), math.Float64frombits(b)), math.NaN()))
}

// oneNaN replaces every NaN by the one in FloatArith.lean.
func oneNaN[T float32 | float64](x, nan T) T {
	if x != x {
		return nan
	}
	return x
}

func calculate[T float32 | float64](op string, x, y T) T {
	switch op {
	case "float-add":
		return x + y
	case "float-sub":
		return x - y
	case "float-mul":
		return x * y
	case "float-min":
		return min(x, y)
	case "float-max":
		return max(x, y)
	}
	return x / y
}

// joinsProducts reports whether the compiler may compute x*y + z with one
// rounding, also when the two operations are in different functions. The
// compiler's rules do so for amd64 from GOAMD64=v3 and never for 386. Other
// processors are taken to do it.
func joinsProducts(src *sourceTable) (bool, error) {
	cmd := exec.Command("go", "env", "GOARCH", "GOAMD64")
	if src != nil {
		cmd.Dir, cmd.Env = src.config.Dir, src.config.Env
	}
	out, err := cmd.Output()
	if err != nil {
		return false, fmt.Errorf("go env: %w", err)
	}
	f := strings.Fields(string(out))
	return len(f) == 0 || f[0] != "386" && (f[0] != "amd64" || len(f) != 2 || f[1] != "v1" && f[1] != "v2"), nil
}

// checkProducts rejects a program with a product and a sum where the compiler
// could join them.
func (p *Program) checkProducts(src *sourceTable) error {
	has := func(ops ...string) bool { return p.floatOp(func(e *Expr) bool { return slices.Contains(ops, e.Op) }) }
	if !has("float-mul") || !has("float-add", "float-sub") {
		return nil
	}
	if joins, err := joinsProducts(src); err != nil || !joins {
		return err
	}
	return fmt.Errorf("floating-point product and sum, which Go may join on this processor")
}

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
	}
	return ""
}

func holdsFloat(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsFloat|types.IsComplex) != 0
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

// wholeCall returns the operation for a call of one of wholeOps. Package math
// itself calls the functions, because their source is under proof too.
func wholeCall(c *ssa.Call) string {
	f := c.Call.StaticCallee()
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != "math" || f.Pkg.Func(f.Name()) != f || c.Parent().Pkg == nil || c.Parent().Pkg.Pkg.Path() == "math" {
		return ""
	}
	switch f.Name() {
	case "Floor", "Ceil", "Trunc", "Round":
		return "float-" + strings.ToLower(f.Name())
	}
	return ""
}

func (l *lowering) floatCall(env bindings, c *ssa.Call) *Expr {
	op := wholeCall(c)
	if op == "" {
		if !bitCast(c.Call.StaticCallee()) {
			return nil
		}
		op = "float-bits"
	}
	x := l.value(env, c.Call.Args[0])
	if x == nil {
		return nil
	}
	return &Expr{Op: op, Type: l.typ(c.Type()), Args: []*Expr{x}}
}
