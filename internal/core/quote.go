package core

import (
	"fmt"
	"slices"
	"strings"
)

// Only literal and binder spelling is shared with the proof surface.
// This path never invokes the executable expression renderer.
func (v *view) quotedTerm(e *Expr) string {
	switch e.Op {
	case "arg":
		name := v.arguments[e.ID]
		if v.encoding == scalarResult && e.Type == "bool" {
			return fmt.Sprintf("(decide (%s = 1))", name)
		}
		return name
	case "param":
		return fmt.Sprintf("p%d", e.ID)
	case "slot":
		return v.slots[e.ID]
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
	}
	return par("Vergo.value " + v.expression(e))
}

// expression quotes the typed operands independently of the executable
// arithmetic emitter. The Lean type checker enforces the input and output
// types of every primitive, including calls to earlier definitions.
func (v *view) expression(e *Expr) string {
	if v.closedIntegers && integerInstruction(e) {
		return v.quoteInteger(e)
	}
	if v.typedInteger(e) {
		return v.typedExpression(e)
	}
	val := func(x string) string { return par(".val " + x) }
	un := func(f, x string) string { return par(".unary " + f + " " + x) }
	bin := func(f, x, y string) string { return par(".binary " + f + " " + x + " " + y) }
	switch e.Op {
	case "const", "slot", "arg", "param":
		return val(v.quotedTerm(e))
	case "make":
		return un(fmt.Sprintf("(fun n : Int => (List.replicate n.toNat %s : %s))", v.zeroTerm(sequenceElem(e.Type)), v.leanType(e.Type)), v.expression(e.Args[0]))
	case "list":
		r := val("([] : " + v.leanType(e.Type) + ")")
		for _, x := range slices.Backward(e.Args) {
			r = bin("List.cons", v.expression(x), r)
		}
		return r
	case "concat", "append":
		return bin("List.append", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "byte-copy":
		return un("(id : List (BitVec 8) → List (BitVec 8))", v.expression(e.Args[0]))
	case "index-byte", "count-byte":
		return bin(byteSearchDefinitions[e.Op], v.expression(e.Args[0]), v.expression(e.Args[1]))
	case steadyOp:
		if len(e.Args) == 0 {
			return par(".val " + v.term(e))
		}
		return un("(fun w => "+steadyTerm(e.ID, "w")+")", v.expression(e.Args[0]))
	case worldOp, answerOp, timePartOp:
		return un("(fun w => "+v.answerTerm(e, "w")+")", v.expression(e.Args[0]))
	case digestOp:
		return un("Vergo.sha256", v.expression(e.Args[0]))
	case arrayBytes:
		return un("Vector.toList", v.expression(e.Args[0]))
	case decimalText, paddedText:
		return v.quotedDecimal(e)
	case sortedList:
		return v.quotedSort(e)
	case zoneOffset, zoneShift:
		return bin(zoneDefinitions[e.Op], v.expression(e.Args[0]), v.expression(e.Args[1]))
	case textSearch:
		return bin("Vergo.indexText", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "decode-rune":
		return bin("Vergo.runeAt", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "next-offset":
		return bin("Vergo.nextOffset", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "substring":
		s := "(s : " + v.leanType(e.Type) + ")"
		prefix := bin("(fun "+s+" (h : Int) => List.take h.toNat s)", v.expression(e.Args[0]), v.expression(e.Args[2]))
		return bin("(fun "+s+" (l : Int) => List.drop l.toNat s)", prefix, v.expression(e.Args[1]))
	case "zero-array":
		c, _ := collectionType(e.Type)
		return val(fmt.Sprintf("(Vector.replicate %d 0 : %s)", c.length, v.leanType(e.Type)))
	case "struct":
		if v.p.Records[e.Type].Linked {
			return un(v.records[e.Type].name+".«of»", v.expression(e.Args[1]))
		}
		ctor := v.records[e.Type].name + ".mk"
		if len(e.Args) == 0 {
			return val(ctor)
		}
		if len(e.Args) == 2 {
			return bin(ctor, v.expression(e.Args[0]), v.expression(e.Args[1]))
		}
		r := un(ctor, v.expression(e.Args[0]))
		for _, field := range e.Args[1:] {
			r = bin("(fun f x => f x)", r, v.expression(field))
		}
		return r
	case "field":
		record := v.records[e.Args[0].Type]
		return un(record.name+"."+record.projections[e.ID], v.expression(e.Args[0]))
	case "extract":
		source := e.Args[0]
		r := v.expression(source)
		if strings.HasPrefix(r, "(.binary (fun f x => f x) ") && (e.Type == "bool" || e.Type == errorFlag || e.Type == dependencyFlag) {
			// A branch expects a Prop. State the type of an applied call's tuple,
			// or Lean takes Prop for the Bool in it before it reaches the function.
			r = par(r + " : Vergo.Expr (" + strings.Join(v.types(v.p.callee(source.ID).Results), " × ") + ")")
		}
		for i := 0; i < e.ID; i++ {
			r = un("Prod.snd", r)
		}
		if e.ID != len(v.p.callee(source.ID).Results)-1 {
			r = un("Prod.fst", r)
		}
		return r
	case "call":
		call := v.callABI(e)
		if call.boundary.Adapter == writerFaultAdapter {
			return val("failed.state")
		}
		if call.encoding == panicResult || v.p.OwnFuel && call.encoding == stepResult {
			return val(v.callBinding(e))
		}
		if call.encoding != directResult {
			if name := v.acyclicCalls[e.Site]; name != "" {
				return val(name)
			}
			if name := v.orderedCalls[e.Site]; name != "" {
				return val(name)
			}
			return val("bound")
		}
		fn := call.ns + ".interpreted"
		if len(e.Args) == 0 {
			return val(fn)
		}
		if len(e.Args) > 2 {
			r := un(fn, v.expression(e.Args[0]))
			for _, a := range e.Args[1:] {
				r = bin("(fun f x => f x)", r, v.expression(a))
			}
			return r
		}
		if len(e.Args) == 1 {
			return un(fn, v.expression(e.Args[0]))
		}
		return bin(fn, v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "lookup":
		if name := v.lookups[longLookup(e)]; name != "" {
			return un(name, v.expression(e.Args[0]))
		}
		var tests strings.Builder
		for pair := e.Args[1:]; len(pair) > 1; pair = pair[2:] {
			fmt.Fprintf(&tests, "if a = %s then %s else ", v.quotedTerm(pair[0]), v.quotedTerm(pair[1]))
		}
		tests.WriteString(v.quotedTerm(e.Args[len(e.Args)-1]))
		return un(fmt.Sprintf("(fun a : %s => (%s : %s))", v.leanType(e.Args[0].Type), &tests, v.leanType(e.Type)), v.expression(e.Args[0]))
	case "map-entry":
		key, elem, m := v.leanType(e.Args[0].Type), v.leanType(e.Args[1].Type), v.leanType(e.Type)
		entry := bin("(fun (k : "+key+") (x : "+elem+") => (k, x))", v.expression(e.Args[0]), v.expression(e.Args[1]))
		return bin("(fun (x : "+par(key)+" × "+par(elem)+") (m : "+m+") => x :: m)", entry, v.expression(e.Args[2]))
	case "map-delete":
		m, key := v.leanType(e.Type), v.leanType(e.Args[1].Type)
		return bin("(fun (m : "+m+") (k : "+key+") => m.filter fun entry => !(entry.1 == k))", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case mapUnion:
		return bin("List.append", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case mapList:
		return un("(fun (m : "+v.leanType(e.Args[0].Type)+") => "+v.mapKeys("m")+")", v.expression(e.Args[0]))
	case mapValues:
		return un("(fun (m : "+v.leanType(e.Args[0].Type)+") => "+v.mapValues("m", e)+")", v.expression(e.Args[0]))
	case "map-key":
		m := v.leanType(e.Args[0].Type)
		return bin("(fun (m : "+m+") (i : Int) => (("+v.mapKeys("m")+"[i.toNat]?).getD "+v.zeroTerm(e.Type)+"))", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "map-get", "map-has":
		m, key := v.leanType(e.Args[0].Type), v.leanType(e.Args[1].Type)
		found := "((m.lookup k).getD " + v.zeroTerm(e.Type) + ")"
		if e.Op == "map-has" {
			found = "(m.lookup k).isSome"
		}
		return bin("(fun (m : "+m+") (k : "+key+") => "+found+")", v.expression(e.Args[0]), v.expression(e.Args[1]))
	case "byte-table":
		if v.machine {
			return un("(BitVec.ofNat 8)", bin("Vergo.read", val(v.tables[e.Value]), un("BitVec.toNat", v.expression(e.Args[0]))))
		}
		return bin("Vergo.read", val(v.tables[e.Value]), v.expression(e.Args[0]))
	case "convert":
		src, dst := e.Args[0].Type, e.Type
		if float(dst) {
			return un(quoteFloatConvert(e, v.leanType(src)), v.expression(e.Args[0]))
		}
		if fixedSigned(src) || fixedSigned(dst) {
			return un("(id : Int → Int)", v.expression(e.Args[0]))
		}
		if v.mixed {
			f := "Int.ofNat"
			if dst != "int" {
				m := modulus(unsignedWidth(dst, v.p.Bits))
				if src == "int" {
					f = fmt.Sprintf("(fun n : Int => (n %% %s).toNat)", m)
				} else {
					f = fmt.Sprintf("(fun n : Nat => n %% %s)", m)
				}
			} else if src != "uint8" {
				m, h := modulus(v.p.Bits), modulus(v.p.Bits-1)
				f = fmt.Sprintf("(fun a : Nat => let n := a %% %s; if n < %s then Int.ofNat n else Int.ofNat n - %s)", m, h, m)
			}
			return un(f, v.expression(e.Args[0]))
		}
		if v.machine {
			src := e.Args[0]
			width := v.width(e.Type)
			cast := fmt.Sprintf("BitVec.ofNat %d a.toNat", width)
			if src.Type == "int" {
				cast = fmt.Sprintf("BitVec.ofInt %d a", width)
			}
			if e.Type == "int" {
				cast = par(cast) + ".toInt"
			}
			return un("(fun a : "+v.leanType(src.Type)+" => "+cast+")", v.expression(src))
		}
		sum, n, ok := wordSum(e)
		if !ok {
			v.reject("unsupported conversion")
			return val("0")
		}
		raw := bin("Nat.add", v.expression(sum.Args[0]), v.expression(sum.Args[1]))
		return bin("Vergo.shr", bin("Vergo.wrap", raw, val(fmt.Sprintf("(2^%d)", v.p.Bits))), val(fmt.Sprint(n)))
	}
	x := v.expression(e.Args[0])
	switch e.Op {
	case "!":
		return un("Bool.not", x)
	case "truncate":
		drop := map[string]string{"float32": "Vergo.Float32.truncate", "float64": "Vergo.Float64.truncate"}[e.Args[0].Type]
		if t := v.leanType(e.Type); t != "Int" {
			return un("(BitVec.ofInt "+strings.TrimPrefix(t, "BitVec ")+")", un(drop, v.expression(e.Args[0])))
		}
		return un(drop, v.expression(e.Args[0]))
	case "float-bits":
		return un(fmt.Sprintf("(id : BitVec %[1]d → BitVec %[1]d)", max(floatWidth(e.Type), floatWidth(e.Args[0].Type))), x)
	case "float-floor":
		return un("Vergo.Float64.floor", x)
	case "float-ceil":
		return un("Vergo.Float64.ceil", x)
	case "float-trunc":
		return un("Vergo.Float64.trunc", x)
	case "float-round":
		return un("Vergo.Float64.round", x)
	case "float-negate":
		return un(leanFloat(e.Type)+".neg", x)
	case "complement":
		if !v.machine && (!v.words || e.Type != "uint64") {
			v.reject("word representation required for complement")
		}
		return un("(fun a : "+v.leanType(e.Type)+" => ~~~a)", x)
	case "len":
		if isArray(e.Args[0].Type) {
			return un("Int.ofNat", un("Vector.size", x))
		}
		if m := e.Args[0].Type; isMap(m) {
			return un("(fun m : "+v.leanType(m)+" => (("+v.mapKeys("m")+".length : Nat) : Int))", x)
		}
		r := un("List.length", x)
		if v.signed {
			return un("Int.ofNat", r)
		}
		return r
	}
	y := v.expression(e.Args[1])
	if fn := quoteFloatOp[e.Op]; fn != "" {
		return bin(leanFloat(e.Type)+fn, x, y)
	}
	t := "Nat"
	switch {
	case v.machine || e.Args[0].Type == "uint16":
		t = v.leanType(e.Args[0].Type)
	case e.Args[0].Type == "bool", e.Args[0].Type == errorFlag, e.Args[0].Type == dependencyFlag:
		t = "Bool"
	case v.words && e.Args[0].Type == "uint64":
		t = "BitVec 64"
	case fixedSigned(e.Args[0].Type), e.Args[0].Type == "int" && v.signed:
		t = v.leanType(e.Args[0].Type)
	}
	op := map[string]string{"==": "=", "!=": "≠", "<": "<", ">": ">", "<=": "≤", ">=": "≥"}[e.Op]
	if op != "" && float(e.Args[0].Type) {
		return bin("(fun a b : "+v.leanType(e.Args[0].Type)+" => decide ("+quoteFloatTest(e, "a", "b")+"))", x, y)
	}
	if op != "" {
		return bin("(fun a b : "+t+" => decide (a "+op+" b))", x, y)
	}
	if e.Op == "store" || e.Op == "put" {
		if v.machine && isSequence(e.Type) {
			update := bin("(fun (xs : "+t+") (i : Int) => xs.set i.toNat)", x, y)
			return bin("(fun (f : "+v.leanType(e.Args[2].Type)+" → "+t+") a => f a)", update, v.expression(e.Args[2]))
		}
		if isArray(e.Type) {
			update := bin("(fun (xs : "+t+") (i : Int) => xs.setIfInBounds i.toNat)", x, y)
			return bin("(fun f a => f a)", update, v.expression(e.Args[2]))
		}
		update := bin("(fun (xs : List Nat) (i : Int) => List.set xs i.toNat)", x, y)
		return bin("(fun (f : Nat → List Nat) (a : Nat) => f a)", update, v.expression(e.Args[2]))
	}
	if e.Op == "read" {
		if v.signed {
			y = un("Int.toNat", y)
		}
		if v.machine {
			return bin("(fun (xs : "+t+") (i : Nat) => (xs[i]?).getD "+v.zeroTerm(e.Type)+")", x, y)
		}
		return bin("Vergo.read", x, y)
	}
	if e.Op == "min" || e.Op == "max" {
		return bin("("+e.Op+" (α := "+t+"))", x, y)
	}
	if v.mixed {
		if e.Type == "int" {
			if e.Op == "/" {
				return bin("Int.tdiv", x, y)
			}
			if e.Op == "%" {
				return bin("Int.tmod", x, y)
			}
		} else if w := unsignedWidth(e.Type, v.p.Bits); w != 0 {
			m := modulus(w)
			switch e.Op {
			case "&":
				return bin("Nat.land", x, y)
			case "|":
				return bin("Nat.lor", x, y)
			case "^":
				return bin("Nat.xor", x, y)
			case "<<", ">>":
				if e.Args[1].Type == "int" {
					y = un("Int.toNat", y)
				}
				if e.Op == ">>" {
					return bin("Nat.shiftRight", x, y)
				}
				return bin(fmt.Sprintf("(fun a n : Nat => if n < %d then (a <<< n) %% %s else 0)", w, m), x, y)
			case "-":
				return bin(fmt.Sprintf("(fun a b : Nat => (a + %s - b) %% %s)", m, m), x, y)
			case "+", "*":
				return bin("Vergo.wrap", bin("(fun a b : Nat => a "+e.Op+" b)", x, y), val(m))
			}
		}
	}
	if v.machine && (e.Op == "<<" || e.Op == ">>") {
		rhs := e.Args[1]
		switch {
		case rhs.Op == "const" && !strings.HasPrefix(rhs.Value, "-"):
		case rhs.Type == "int":
			y = un("Int.toNat", y)
		default:
			y = un("BitVec.toNat", y)
		}
		if e.Op == ">>" {
			return bin("(fun (a : "+t+") (n : Nat) => a >>> n)", x, y)
		}
		width := fmt.Sprint(v.width(e.Type))
		shifted := "a <<< n"
		if e.Type == "int" {
			shifted = "((BitVec.ofInt " + width + " a) <<< n).toInt"
		}
		return bin("(fun (a : "+t+") (n : Nat) => if n < "+width+" then "+shifted+" else 0)", x, y)
	}
	if v.machine && e.Op == "&^" {
		return bin("(fun a b : "+t+" => a &&& (~~~b))", x, y)
	}
	if e.Op == "&^" {
		return bin("Vergo.bitclear", x, y)
	}
	if v.words && e.Args[0].Type == "uint64" || v.machine && e.Type != "int" {
		op := map[string]string{"+": "+", "-": "-", "*": "*", "&": "&&&", "|": "|||", "^": "^^^", "<<": "<<<", ">>": ">>>"}[e.Op]
		right := t
		if op == "<<<" || op == ">>>" {
			right = "Nat"
		}
		return bin("(fun (a : "+t+") (b : "+right+") => a "+op+" b)", x, y)
	}
	if e.Type == "uint64" && e.Op == "-" {
		return bin("(fun a b => Vergo.sub a b 18446744073709551616)", x, y)
	}
	if e.Type == "uint8" && e.Op == "-" {
		x = bin("Nat.add", x, val("256"))
	}
	if e.Type == "int" && e.Op == "*" && v.acyclicCalls == nil {
		return bin("Int.mul", x, y)
	}
	if t == "Int" && e.Op == "/" {
		return bin("Int.tdiv", x, y)
	}
	r := bin("(fun a b : "+t+" => a "+e.Op+" b)", x, y)
	if e.Type == "int" || e.Op == "/" || e.Op == "%" {
		return r
	}
	m := "18446744073709551616"
	if e.Type == "uint8" {
		m = "256"
	}
	return bin("Vergo.wrap", r, val(m))
}

// stated is x, which quotedTerm made from the list e, for a place that asks for
// its length. Lean has to know its type before it reads a call that gets one
// argument at a time.
func (v *view) stated(e *Expr, x string) string {
	if (e.Op == "call" || e.Op == "extract") && strings.HasPrefix(x, "(Vergo.value ") && strings.Contains(x, "(.binary (fun f x => f x) ") {
		return par(x + " : " + v.leanType(e.Type))
	}
	return x
}
