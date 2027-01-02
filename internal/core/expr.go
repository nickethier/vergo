package core

import (
	"encoding/hex"
	"fmt"
	"slices"
	"strings"
)

// Literal bytes cross JSON as hexadecimal so malformed UTF-8 survives unchanged.
func byteLiteral(s string) string {
	raw, _ := hex.DecodeString(s)
	if len(raw) > 256 && !slices.ContainsFunc(raw, func(b byte) bool { return b != 0 }) {
		// Only the length matters, for the bounds check of a long table.
		return fmt.Sprintf("(List.replicate %d 0 : List (BitVec 8))", len(raw))
	}
	xs := make([]string, len(raw))
	for i, x := range raw {
		xs[i] = fmt.Sprint(x)
	}
	return "([" + strings.Join(xs, ", ") + "] : List (BitVec 8))"
}

// zeroTerm is the value of a read outside a slice. Every read is checked
// first, so no result depends on it.
func (v *view) zeroTerm(t string) string {
	if r, ok := v.p.Records[t]; ok {
		if r.Linked {
			return par(v.records[t].name + ".null")
		}
		fields := make([]string, len(r.Fields))
		for i, f := range r.Fields {
			fields[i] = v.zeroTerm(f.Type)
		}
		return par(app(v.records[t].name+".mk", fields))
	}
	switch c, ok := collectionType(t); {
	case ok && c.length >= 0:
		return fmt.Sprintf("(Vector.replicate %d 0)", c.length)
	case ok, isList(t), isMap(t):
		return "[]"
	case t == "bool", t == errorFlag, t == dependencyFlag:
		return "false"
	}
	return "0"
}

// mapKeys lists the keys of a map once each. Entries that an earlier one hides
// are not part of the Go map.
func (v *view) mapKeys(m string) string { return "(" + m + ".map Prod.fst).eraseDups" }

// mapValues lists the elements in the order of the keys.
func (v *view) mapValues(m string, e *Expr) string {
	return v.mapKeys(m) + ".map fun k => (" + m + ".lookup k).getD " + v.zeroTerm(sequenceElem(e.Type))
}

func par(s string) string { return "(" + s + ")" }
func (v *view) relation(e *Expr) string {
	op := map[string]string{"==": "=", "!=": "≠", "<": "<", ">": ">", "<=": "≤", ">=": "≥"}[e.Op]
	if op == "" {
		return v.term(e)
	}
	if float(e.Args[0].Type) {
		return floatRelation(e, v.term(e.Args[0]), v.term(e.Args[1]))
	}
	return v.term(e.Args[0]) + " " + op + " " + v.term(e.Args[1])
}
func (v *view) term(e *Expr) string {
	if v.typedInteger(e) {
		return v.typedTerm(e)
	}
	switch e.Op {
	case "const":
		if v.p.Records[e.Type].Linked {
			return par(v.records[e.Type].name + ".null")
		}
		if e.Type == "string" {
			return v.text(e.Value)
		}
		if isMap(e.Type) || isSequence(e.Type) {
			return par("[] : " + v.leanType(e.Type))
		}
		if fixedSigned(e.Type) {
			return par(e.Value + " : Int")
		}
		if float(e.Type) {
			return floatLiteral(e)
		}
		if e.Type == "uint16" {
			return par(e.Value + " : " + v.leanType(e.Type))
		}
		if strings.HasPrefix(e.Value, "-") {
			return par(e.Value)
		}
		return e.Value
	case "param":
		return fmt.Sprintf("p%d", e.ID)
	case "slot":
		return v.slots[e.ID]
	case "arg":
		if v.encoding == scalarResult && e.Type == "bool" {
			return "(decide (" + v.arguments[e.ID] + " = 1))"
		}
		return v.arguments[e.ID]
	case "make":
		return fmt.Sprintf("(List.replicate (Int.toNat %s) %s : %s)", v.term(e.Args[0]), v.zeroTerm(sequenceElem(e.Type)), v.leanType(e.Type))
	case "list":
		items := make([]string, len(e.Args))
		for i, x := range e.Args {
			items[i] = v.term(x)
		}
		return par("[" + strings.Join(items, ", ") + "] : " + v.leanType(e.Type))
	case "concat", "append":
		return par(v.term(e.Args[0]) + " ++ " + v.term(e.Args[1]))
	case "byte-copy":
		return v.term(e.Args[0])
	case sortedList:
		return v.sortTerm(e)
	case "index-byte", "count-byte":
		return par(byteSearchDefinitions[e.Op] + " " + v.term(e.Args[0]) + " " + v.term(e.Args[1]))
	case steadyOp:
		text := "[]"
		if len(e.Args) != 0 {
			text = v.term(e.Args[0])
		}
		return steadyTerm(e.ID, text)
	case worldOp, answerOp, timePartOp:
		return v.answerTerm(e, v.term(e.Args[0]))
	case digestOp:
		return par("Vergo.sha256 " + v.term(e.Args[0]))
	case arrayBytes:
		return par("Vector.toList " + v.term(e.Args[0]))
	case decimalText, paddedText:
		return v.decimalTerm(e)
	case zoneOffset, zoneShift:
		return par(zoneDefinitions[e.Op] + " " + v.term(e.Args[0]) + " " + v.term(e.Args[1]))
	case textSearch:
		return par("Vergo.indexText " + v.term(e.Args[0]) + " " + v.term(e.Args[1]))
	case "decode-rune", "next-offset":
		fn := "Vergo.runeAt"
		if e.Op == "next-offset" {
			fn = "Vergo.nextOffset"
		}
		return par(fn + " " + v.term(e.Args[0]) + " " + v.term(e.Args[1]))
	case "substring":
		return fmt.Sprintf("((%s.take (Int.toNat %s)).drop (Int.toNat %s))", v.term(e.Args[0]), v.term(e.Args[2]), v.term(e.Args[1]))
	case "zero-array":
		c, _ := collectionType(e.Type)
		return fmt.Sprintf("(Vector.replicate %d 0 : %s)", c.length, v.leanType(e.Type))
	case "struct":
		if v.p.Records[e.Type].Linked {
			return par(v.records[e.Type].name + ".«of» " + v.term(e.Args[1]))
		}
		fields := make([]string, len(e.Args))
		for i, x := range e.Args {
			fields[i] = v.term(x)
		}
		return par(app(v.records[e.Type].name+".mk", fields))
	case "field":
		return v.term(e.Args[0]) + "." + v.records[e.Args[0].Type].projections[e.ID]
	case "extract":
		r := v.term(e.Args[0]) + strings.Repeat(".2", e.ID)
		if e.ID+1 < len(v.p.callee(e.Args[0].ID).Results) {
			r += ".1"
		}
		return r
	case "call":
		call := v.callABI(e)
		if call.boundary.Adapter == writerFaultAdapter {
			return "failed.state"
		}
		if call.encoding == panicResult || v.p.OwnFuel && call.encoding == stepResult {
			return v.callBinding(e)
		}
		if call.encoding != directResult {
			if name := v.acyclicCalls[e.Site]; name != "" {
				return name
			}
			if name := v.orderedCalls[e.Site]; name != "" {
				return name
			}
			return "bound"
		}
		f := call.ns + ".implementation"
		for _, a := range e.Args {
			f += " " + v.term(a)
		}
		return par(f)
	case "==", "!=", "<", "<=", ">", ">=":
		return par("decide " + par(v.relation(e)))
	case "convert":
		src := e.Args[0]
		if float(e.Type) {
			return floatConvertTerm(e, v.term(src), v.leanType(src.Type))
		}
		if fixedSigned(src.Type) || fixedSigned(e.Type) {
			// Validation admits only value-preserving signed conversions
			// involving a fixed-width signed integer.
			return par(v.term(src) + " : Int")
		}
		if v.mixed {
			return v.integerTerm(e)
		}
		if v.machine {
			x := v.term(src)
			cast := fmt.Sprintf("BitVec.ofInt %d %s", v.width(e.Type), x)
			if src.Type != "int" {
				cast = fmt.Sprintf("BitVec.ofNat %d %s", v.width(e.Type), v.natTerm(src))
			}
			if e.Type == "int" {
				return par(cast) + ".toInt"
			}
			return par(cast)
		}
		return v.shift(e)
	case "lookup":
		if name := v.lookups[longLookup(e)]; name != "" {
			return par(name + " " + v.term(e.Args[0]))
		}
		// Name a computed key once instead of repeating it in every test.
		key, computed := v.term(e.Args[0]), !slices.Contains([]string{"arg", "slot", "param"}, e.Args[0].Op)
		x := key
		if computed {
			x = "key"
		}
		r := v.term(e.Args[len(e.Args)-1])
		for i := len(e.Args) - 3; i > 0; i -= 2 {
			r = "if " + x + " = " + v.term(e.Args[i]) + " then " + v.term(e.Args[i+1]) + " else " + r
		}
		r = par(r + " : " + v.leanType(e.Type))
		if computed {
			r = par("(fun key : " + v.leanType(e.Args[0].Type) + " => " + r + ") " + key)
		}
		return r
	case "byte-table":
		return v.integerTerm(e)
	}
	x := v.term(e.Args[0])
	switch e.Op {
	case "map-entry":
		return par(par(x+", "+v.term(e.Args[1])) + " :: " + v.term(e.Args[2]))
	case "map-delete":
		return "(" + x + ".filter fun entry => !(entry.1 == " + v.term(e.Args[1]) + "))"
	case mapUnion:
		return par(x + " ++ " + v.term(e.Args[1]))
	case mapList:
		return "(" + v.mapKeys(x) + ")"
	case mapValues:
		return "(" + v.mapValues(x, e) + ")"
	case "map-get":
		return "((" + x + ".lookup " + v.term(e.Args[1]) + ").getD " + v.zeroTerm(e.Type) + ")"
	case "map-key":
		return "((" + v.mapKeys(x) + "[" + v.term(e.Args[1]) + ".toNat]?).getD " + v.zeroTerm(e.Type) + ")"
	case "map-has":
		return "(" + x + ".lookup " + v.term(e.Args[1]) + ").isSome"
	case "len":
		if isMap(e.Args[0].Type) {
			return par("(" + v.mapKeys(x) + ".length : Nat) : Int")
		}
		if c, ok := collectionType(e.Args[0].Type); ok && c.length >= 0 {
			return fmt.Sprintf("(%d : Int)", c.length)
		}
		if v.signed {
			return par(x + ".length : Int")
		}
		return x + ".length"
	case "!":
		return par("!" + x)
	case "truncate":
		x := leanFloat(e.Args[0].Type) + ".truncate " + v.term(e.Args[0])
		if goInteger(e.Type, v.p.Bits).signed {
			return par(x)
		}
		return par(fmt.Sprintf("BitVec.ofInt %d (%s)", v.width(e.Type), x))
	case "float-bits":
		return x
	case "float-floor", "float-ceil", "float-trunc", "float-round":
		return par(leanFloat(e.Type) + "." + wholeOps[e.Op] + " " + x)
	case "float-negate":
		return par(leanFloat(e.Type) + ".neg " + x)
	case "complement":
		if !v.machine && (!v.words || e.Type != "uint64") {
			v.reject("word representation required for complement")
		}
		return par("~~~" + x)
	}
	y := v.term(e.Args[1])
	if floatArithmetic(e) || floatOrders(e.Op) {
		return par(leanFloat(e.Type) + "." + strings.TrimPrefix(e.Op, "float-") + " " + x + " " + y)
	}
	if e.Op == "store" || e.Op == "put" || e.Op == "read" {
		if isArray(e.Type) {
			return par(x + ".setIfInBounds (Int.toNat " + y + ") " + v.term(e.Args[2]))
		}
		if v.signed && e.Args[1].Op == "const" {
			y = par("Int.toNat " + y)
		} else if v.signed {
			y += ".toNat"
		}
		if e.Op != "read" {
			return par(x + ".set " + y + " " + v.term(e.Args[2]))
		}
		return "((" + x + "[" + y + "]?).getD " + v.zeroTerm(e.Type) + ")"
	}
	if e.Op == "min" || e.Op == "max" {
		return par(e.Op + " " + x + " " + y)
	}
	if v.machine && (e.Op == "<<" || e.Op == ">>") {
		return v.machineShift(e, x, y)
	}
	if v.words && e.Type == "uint64" || v.machine && e.Type != "int" {
		op := map[string]string{"+": "+", "-": "-", "*": "*", "&": "&&&", "|": "|||", "^": "^^^", "<<": "<<<", ">>": ">>>"}[e.Op]
		if e.Op == "&^" {
			return par(x + " &&& (~~~" + y + ")")
		}
		if op == "" {
			v.reject("unsupported word operation")
		}
		if e.Op == "<<" || e.Op == ">>" {
			if e.Args[1].Op != "const" {
				v.reject("expected a constant shift")
			}
			y = par(y + " : Nat")
		}
		return par(x + " " + op + " " + y)
	}
	if v.mixed {
		if (e.Type == "int" && (e.Op == "/" || e.Op == "%" || e.Op == "*")) ||
			(unsignedWidth(e.Type, v.p.Bits) != 0 && e.Op != "&^" && e.Op != "/" && e.Op != "%") {
			return v.integerTerm(e)
		}
	}
	switch e.Op {
	case "+", "-", "/", "%", "*":
	default:
		v.reject("unsupported arithmetic " + e.Op)
	}
	if e.Type == "int" {
		if e.Op != "+" && e.Op != "-" && e.Op != "/" && !(v.signed && e.Op == "*") {
			v.reject("unsupported int arithmetic")
		}
		if v.signed && e.Op == "/" {
			return par("Int.tdiv " + x + " " + y)
		}
		return par(x + " " + e.Op + " " + y)
	}
	if e.Type != "uint8" && e.Type != "uint64" {
		v.reject("unsupported element arithmetic")
	}
	if e.Op == "/" || e.Op == "%" {
		return par(x + " " + e.Op + " " + y)
	}
	m := "18446744073709551616"
	if e.Type == "uint8" {
		m = "256"
	}
	if e.Op == "-" {
		if e.Type == "uint8" {
			return par(par(x+" + 256 - "+y) + " % 256")
		}
		return par("if " + y + " ≤ " + x + " then " + x + " - " + y + " else " + x + " + " + m + " - " + y)
	}
	s := par(x + " " + e.Op + " " + y)
	return par(s + " % " + m)
}

func (v *view) machineShift(e *Expr, x, count string) string {
	x = par(x + " : " + v.leanType(e.Type))
	switch rhs := e.Args[1]; {
	case rhs.Op == "const" && !strings.HasPrefix(rhs.Value, "-"):
		count = par(count + " : Nat")
	case rhs.Type == "int":
		count = par("Int.toNat " + count)
	default:
		count += ".toNat"
	}
	if e.Op == ">>" {
		return par(x + " >>> " + count)
	}
	width := fmt.Sprint(v.width(e.Type))
	shifted := par(x + " <<< " + count)
	if e.Type == "int" {
		shifted = par(par("BitVec.ofInt "+width+" "+x)+" <<< "+count) + ".toInt"
	}
	// Avoid allocating the shifted intermediate when every bit is discarded.
	return branch(count+" < "+width, shifted, "0")
}

// Recognize the machine operation int(uint(a+b)>>n), independent of its
// surrounding graph. A positive shift makes the final cast exact.
func wordSum(e *Expr) (*Expr, uint64, bool) {
	if e.Op != "convert" || e.Type != "int" {
		return nil, 0, false
	}
	s := e.Args[0]
	if s.Op != ">>" || s.Args[1].Op != "const" || s.Args[0].Op != "convert" || s.Args[0].Type != "uint" {
		return nil, 0, false
	}
	sum := s.Args[0].Args[0]
	if sum.Op != "+" || sum.Type != "int" {
		return nil, 0, false
	}
	var n uint64
	if _, err := fmt.Sscan(s.Args[1].Value, &n); err != nil || n == 0 || n >= 64 {
		return nil, 0, false
	}
	return sum, n, true
}
func (v *view) shift(e *Expr) string {
	sum, n, ok := wordSum(e)
	if !ok || n >= uint64(v.p.Bits) || v.signed || v.encoding != optionalResult {
		v.reject("unsupported integer conversion")
		return "0"
	}
	if v.mid != nil && checkKey(v.mid) != checkKey(e) {
		v.reject("multiple distinct word shifts")
	}
	v.mid, v.wrapped = e, sum
	x, y := v.term(sum.Args[0]), v.term(sum.Args[1])
	return par("midpoint " + x + " " + y)
}
