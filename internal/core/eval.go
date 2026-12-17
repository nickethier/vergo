package core

import (
	"cmp"
	"encoding/hex"
	"errors"
	"fmt"
	"slices"
	"strconv"
	"unicode/utf8"
)

var (
	ErrInvalid = errors.New("invalid operation or out-of-bounds access")
	ErrPanic   = errors.New("panic")
	// Preserve ErrInvalid classification for older evaluator callers.
	ErrNegativeShift = fmt.Errorf("negative shift count: %w (%w)", ErrPanic, ErrInvalid)
	ErrFuel          = errors.New("loop visit budget exhausted")
	ErrDivideByZero  = errors.New("integer divide by zero")
)

// Value uses the declared IR type. Word holds a zero-extended unsigned
// number, a sign-extended signed integer (decode via int64), or 0/1 for a boolean.
// Slice holds elements encoded like Word or raw string bytes. Arrays and strings
// use immutable versions internally and are copied at result boundaries.
// Fields holds struct members or intermediate tuple results. Slice and
// Fields inputs are borrowed and must remain stable throughout evaluation.
type Value struct {
	Word   uint64
	Slice  []uint64
	Fields []Value
}

// Eval calls a validated program. A loop charges one visit per execution
// of its header, including the final return test. Each callee gets its own
// visit budget. ErrFuel is inconclusive about termination.
func Eval(p *Program, args []Value) ([]Value, error) {
	return p.legacy(Execute(p, args))
}

// EvalFuel overrides the outermost loop budget, including the final exit
// check. Callees still receive their normal input-dependent budgets.
func EvalFuel(p *Program, args []Value, fuel int) ([]Value, error) {
	return p.legacy(ExecuteFuel(p, args, fuel))
}

func evaluate(p *Program, args []Value, limit *int) ([]Value, error) {
	if err := Validate(p); err != nil {
		return nil, err
	}
	if len(args) != len(p.Inputs) {
		return nil, fmt.Errorf("got %d arguments, want %d", len(args), len(p.Inputs))
	}
	for i, t := range p.Inputs {
		if !p.validArgument(t, args[i]) {
			return nil, fmt.Errorf("argument %d is not a %s: %w", i, t, ErrInvalid)
		}
	}
	if p.HasStorage() {
		return evalStorage(p, args, limit)
	}
	fuel := defaultFuel(p, args)
	if limit != nil {
		fuel = uint64(*limit)
	}
	return invoke(p, args, fuel, recursionDepth(p, args))
}

func (p *Program) validArgument(t string, a Value) bool {
	if r, ok := p.Records[t]; ok {
		if a.Word != 0 || a.Slice != nil || len(a.Fields) != len(r.Fields) {
			return false
		}
		for i, f := range r.Fields {
			if !p.validArgument(f.Type, a.Fields[i]) || f.Name == "_" && !zeroValue(a.Fields[i]) {
				return false
			}
		}
		return true
	}
	bits := p.Bits
	if c, ok := collectionType(t); ok {
		if a.Word != 0 || a.Fields != nil || uint64(len(a.Slice)) >= uint64(1)<<(bits-1) ||
			c.length >= 0 && len(a.Slice) != c.length {
			return false
		}
		if goInteger(c.elem, bits).width < 64 {
			for _, x := range a.Slice {
				if narrow(x, c.elem, bits) != x {
					return false
				}
			}
		}
		return true
	}
	return a.Slice == nil && a.Fields == nil && narrow(a.Word, t, bits) == a.Word && (t != "bool" || a.Word <= 1)
}

func zeroValue(v Value) bool {
	if v.Word != 0 || len(v.Slice) != 0 {
		return false
	}
	for _, f := range v.Fields {
		if !zeroValue(f) {
			return false
		}
	}
	return true
}

// Comparable values contain only words and records of comparable values.
// Snapshots describe Go values. Keep their host-side field arrays independent
// even when two views denote the same object or a copy retained nested fields.
func cloneSnapshot(v Value) Value {
	v.Fields = slices.Clone(v.Fields)
	for i, x := range v.Fields {
		v.Fields[i] = cloneSnapshot(x)
	}
	return v
}

func equalValue(x, y Value) bool {
	return x.Word == y.Word && slices.EqualFunc(x.Fields, y.Fields, equalValue)
}

type frame struct {
	p           *Program
	args, slots []Value
	// A checked expression can also appear in a branch or a return.
	// Reuse the original value until the next simultaneous slot update.
	cache   map[*Expr]Value
	effects map[int]Value
	depth   uint64
}

// A bounded repair pass can scan the window in both directions.
// The contract proof must establish sufficiency of this budget.
const scanFuelFactor = 20

func defaultFuel(p *Program, args []Value) uint64 {
	// General control flow has no inferred length bound. Use the same
	// finite exploration budget as scalar loops, even for a slice input.
	if p.genericLoop() {
		return 256
	}
	for i, t := range p.Inputs {
		if isSlice(t) {
			visits := uint64(len(args[i].Slice)) + 1
			if threeCursorLoop(p) {
				if visits > ^uint64(0)/scanFuelFactor {
					return ^uint64(0)
				}
				return scanFuelFactor * visits
			}
			if nestedHeaders(p) && hasWritableCallees(p) {
				if visits > (^uint64(0)-1)/2 {
					return ^uint64(0)
				}
				return 2*visits + 1
			}
			if nestedHeaders(p) {
				// Saturate the executable counter. Lean uses unbounded Nat fuel.
				if visits > ^uint64(0)/visits {
					return ^uint64(0)
				}
				return visits * visits
			}
			return visits
		}
	}
	return 256
}

func recursionDepth(p *Program, args []Value) uint64 {
	if p.Recursive {
		return uint64(len(args[0].Slice)) + 1
	}
	return 0
}

func invoke(p *Program, args []Value, fuel, depth uint64) ([]Value, error) {
	if p.Recursive && depth == 0 {
		return nil, ErrFuel
	}
	f := frame{p: p, args: args, cache: make(map[*Expr]Value), depth: depth}
	n := p.Entry
	for {
		// Partial operations must execute even if their results are unused.
		// Checks in untaken branches are not evaluated.
		for i, e := range n.Checks {
			if _, err := f.expr(e); err != nil {
				if p.genericLoop() && p.Writable && err == ErrBounds {
					state, fault := f.expr(e.Args[0])
					if fault != nil {
						return nil, fault
					}
					return []Value{{Slice: slices.Clone(state.Slice)}}, err
				}
				if p.FailureState {
					return f.failure(n.OnFailure[i], err)
				}
				return nil, err
			}
		}
		switch n.Kind {
		case "panic":
			if p.FailureState {
				return f.failure(n.Values, ErrPanic)
			}
			return nil, ErrPanic
		case "branch":
			cond, err := f.expr(n.Cond)
			if err != nil {
				return nil, err
			}
			if cond.Word != 0 {
				n = n.Yes
			} else {
				n = n.No
			}
		case "return", "next":
			vs, err := f.values(n.Values)
			if err != nil {
				return nil, err
			}
			if n.Kind == "return" {
				for i, t := range p.Results {
					if p.HasMemoryPair() && i >= len(vs)-2 {
						vs[i] = cloneSnapshot(vs[i])
					}
					if t == "string" || isArray(t) || p.Writable && i == len(vs)-1 {
						vs[i].Slice = slices.Clone(vs[i].Slice)
					}
				}
				return vs, nil
			}
			if fuel == 0 {
				return nil, ErrFuel
			}
			fuel--
			f.slots = vs
			clear(f.cache)
			clear(f.effects)
			n = p.Step
		default:
			return nil, ErrInvalid
		}
	}
}

func (f *frame) values(es []*Expr) ([]Value, error) {
	vs := make([]Value, len(es))
	for i, e := range es {
		v, err := f.expr(e)
		if err != nil {
			return nil, err
		}
		vs[i] = v
	}
	return vs, nil
}

func (f *frame) expr(e *Expr) (Value, error) {
	switch e.Op {
	case "arg":
		return f.args[e.ID], nil
	case "slot":
		return f.slots[e.ID], nil
	}
	if e.needsSite() {
		if v, ok := f.effects[e.Site]; ok {
			return v, nil
		}
	} else if v, ok := f.cache[e]; ok {
		return v, nil
	}
	var v Value
	switch e.Op {
	case "struct":
		fields, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v.Fields = fields
	case "field", "extract":
		r, err := f.expr(e.Args[0])
		if err != nil {
			return Value{}, err
		}
		v = r.Fields[e.ID]
	case "call":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		callee := f.p.callee(e.ID)
		depth := recursionDepth(callee, args)
		if e.ID == selfCallee {
			depth = f.depth - 1
		}
		results, err := invoke(callee, args, defaultFuel(callee, args), depth)
		if err != nil {
			return Value{}, err
		}
		if len(results) == 1 {
			v = results[0]
		} else {
			v.Fields = results
		}
	case "byte-copy":
		// Converted bytes are immutable within this model. Return boundaries
		// already copy strings and writable slice results are disallowed.
		return f.expr(e.Args[0])
	case "concat":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		if len(args[0].Slice) > 1<<24-len(args[1].Slice) {
			return Value{}, fmt.Errorf("string concatenation exceeds evaluator limit: %w", ErrInvalid)
		}
		v.Slice = slices.Concat(args[0].Slice, args[1].Slice)
	case "substring":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		lo, hi := args[1].Word, args[2].Word
		if lo > hi || hi > uint64(len(args[0].Slice)) {
			return Value{}, ErrBounds
		}
		v.Slice = args[0].Slice[lo:hi]
	case "zero-array":
		c, _ := collectionType(e.Type)
		v.Slice = make([]uint64, c.length)
	case "store":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		index := args[1].Word
		if index >= uint64(len(args[0].Slice)) {
			return Value{}, ErrBounds
		}
		v.Slice = slices.Clone(args[0].Slice)
		v.Slice[index] = args[2].Word
	default:
		if e.Op == "const" && e.Type == "string" {
			raw, _ := hex.DecodeString(e.Value)
			v.Slice = make([]uint64, len(raw))
			for i, x := range raw {
				v.Slice[i] = uint64(x)
			}
			break
		}
		w, err := f.word(e)
		if err != nil {
			return Value{}, err
		}
		v = Value{Word: narrow(w, e.Type, f.p.Bits)}
	}
	if e.needsSite() {
		if f.effects == nil {
			f.effects = make(map[int]Value)
		}
		f.effects[e.Site] = v
	} else {
		f.cache[e] = v
	}
	return v, nil
}

// Applying the output width on every operation also preserves the bits
// in int -> uint -> int conversions after signed midpoint addition.
func narrow(w uint64, typ string, bits int) uint64 {
	d := goInteger(typ, bits)
	if d.width == 0 || d.width == 64 {
		return w
	}
	// Shift out the high bits, then extend the destination sign bit for
	// signed values. This also normalizes results after a narrowing cast.
	shift := 64 - d.width
	if d.signed {
		return uint64(int64(w<<shift) >> shift)
	}
	return w << shift >> shift
}

func boolWord(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func signedBounds(bits int) (min, max int64) {
	max = int64((uint64(1) << (bits - 1)) - 1)
	return -max - 1, max
}

func (f *frame) word(e *Expr) (uint64, error) {
	switch e.Op {
	case "const":
		if width := signedWidth(e.Type, f.p.Bits); width != 0 {
			n, err := strconv.ParseInt(e.Value, 10, width)
			return uint64(n), err
		}
		if isSlice(e.Type) {
			return 0, nil
		}
		switch e.Type {
		case "bool", errorFlag:
			return boolWord(e.Value == "true"), nil
		default:
			return strconv.ParseUint(e.Value, 10, 64)
		}

	}
	a, err := f.expr(e.Args[0])
	if err != nil {
		return 0, err
	}
	x := a.Word
	switch e.Op {
	case "len":
		return uint64(len(a.Slice)), nil
	case "!":
		return 1 - x, nil
	case "complement":
		return ^x, nil
	case "convert":
		return x, nil
	case "byte-table":
		var b [1]byte
		_, err := hex.Decode(b[:], []byte(e.Value[2*x:2*x+2]))
		return uint64(b[0]), err
	}
	b, err := f.expr(e.Args[1])
	if err != nil {
		return 0, err
	}
	y := b.Word
	if e.Op == "next-offset" || e.Op == "decode-rune" {
		// Invalid offsets are unreachable from Go range. Define them for
		// replay of well-typed IR with arbitrary integer operands.
		if y >= uint64(len(a.Slice)) {
			if e.Op == "next-offset" {
				return y, nil
			}
			return utf8.RuneError, nil
		}
		var buf [utf8.UTFMax]byte
		tail := a.Slice[y:]
		n := min(len(tail), len(buf))
		for i, b := range tail[:n] {
			buf[i] = byte(b)
		}
		r, width := utf8.DecodeRune(buf[:n])
		if e.Op == "decode-rune" {
			return uint64(r), nil
		}
		return y + uint64(width), nil
	}
	if _, ok := f.p.Records[e.Args[0].Type]; ok {
		return boolWord(equalValue(a, b) == (e.Op == "==")), nil
	}
	signed := signedWidth(e.Args[0].Type, f.p.Bits) != 0
	// Preserve the range-checked index convention of legacy sorting loops.
	checkedIndex := e.Type == "int" && f.p.checkedLoopIndices()
	switch e.Op {
	case "read":
		if y >= uint64(len(a.Slice)) {
			return 0, ErrBounds
		}
		return a.Slice[y], nil
	case "+":
		if checkedIndex {
			min, max := signedBounds(f.p.Bits)
			a, b := int64(x), int64(y)
			if (b > 0 && a > max-b) || (b < 0 && a < min-b) {
				return 0, ErrRepresentation
			}
		}
		return x + y, nil
	case "-":
		if checkedIndex {
			min, max := signedBounds(f.p.Bits)
			a, b := int64(x), int64(y)
			if (b > 0 && a < min+b) || (b < 0 && a > max+b) {
				return 0, ErrRepresentation
			}
		}
		return x - y, nil
	case "*":
		product := x * y
		if checkedIndex {
			min, max := signedBounds(f.p.Bits)
			a, b, r := int64(x), int64(y), int64(product)
			// Division detects a wrapped product except for Go's MinInt/-1 case.
			if r < min || r > max || b != 0 && (r/b != a || b == -1 && a == min) {
				return 0, ErrRepresentation
			}
		}
		return product, nil
	case "/", "%":
		if y == 0 {
			return 0, ErrDivideByZero
		}
		if e.Op == "/" {
			if signed {
				if checkedIndex {
					min, _ := signedBounds(f.p.Bits)
					if int64(x) == min && int64(y) == -1 {
						return 0, ErrRepresentation
					}
				}
				return uint64(int64(x) / int64(y)), nil
			}
			return x / y, nil
		}
		if signed {
			return uint64(int64(x) % int64(y)), nil
		}
		return x % y, nil
	case "&":
		return x & y, nil
	case "|":
		return x | y, nil
	case "^":
		return x ^ y, nil
	case "&^":
		return x &^ y, nil
	case "<<", ">>":
		if signedWidth(e.Args[1].Type, f.p.Bits) != 0 && int64(y) < 0 {
			return 0, ErrNegativeShift
		}
		if e.Op == "<<" {
			return x << y, nil
		}
		if signed {
			return uint64(int64(x) >> y), nil
		}
		return x >> y, nil
	}
	order := cmp.Compare(x, y)
	if e.Args[0].Type == "string" {
		order = slices.Compare(a.Slice, b.Slice)
	} else if signed {
		order = cmp.Compare(int64(x), int64(y))
	}
	switch e.Op {
	case "min", "max":
		if (order < 0) == (e.Op == "min") {
			return x, nil
		}
		return y, nil
	case "==":
		return boolWord(order == 0), nil
	case "!=":
		return boolWord(order != 0), nil
	case "<":
		return boolWord(order < 0), nil
	case "<=":
		return boolWord(order <= 0), nil
	case ">":
		return boolWord(order > 0), nil
	case ">=":
		return boolWord(order >= 0), nil
	}
	return 0, ErrInvalid
}
