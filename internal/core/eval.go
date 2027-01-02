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
	// The evaluator knows what unknown code returns only from EvalAnswers.
	ErrUnknownCall = errors.New("call to code from outside")
	ErrRange       = errors.New("floating-point number outside the range of the integer type")
)

// Value uses the declared IR type. Word holds a zero-extended unsigned
// number, a sign-extended signed integer (decode via int64), or 0/1 for a boolean.
// Slice holds elements encoded like Word or raw string bytes. Arrays and strings
// use immutable versions internally and are copied at result boundaries.
// Fields holds struct members, intermediate tuple results or the elements of
// a slice of strings, Booleans or structs. Slice and
// Fields inputs are borrowed and must remain stable throughout evaluation.
type Value struct {
	Word   uint64
	Slice  []uint64
	Fields []Value
}

// Eval calls a validated program. A loop charges one visit per execution
// of its header, including the final return test. Explicit-fuel calls
// share the remaining visits. Legacy loops keep separate budgets.
// ErrFuel is inconclusive about termination.
func Eval(p *Program, args []Value) ([]Value, error) {
	return p.legacy(Execute(p, args))
}

// EvalFuel overrides the outermost loop budget, including the final exit
// check. Only legacy callees receive separate input-dependent budgets.
func EvalFuel(p *Program, args []Value, fuel int) ([]Value, error) {
	return p.legacy(ExecuteFuel(p, args, fuel))
}

// Answer names one part of what a call to unknown code returns. Two calls of one
// run have different keys.
type Answer struct {
	Call string
	Key  []uint64
	Part int
	Type string
}

// EvalAnswers is EvalFuel for a program with calls to unknown code, whose
// results come from answer.
func EvalAnswers(p *Program, args []Value, fuel int, answer func(Answer) Value) ([]Value, error) {
	r, err := evaluateWith(p, args, &fuel, answer)
	return p.legacy(r.Outcome, err)
}

func evaluate(p *Program, args []Value, limit *int) (Execution, error) {
	return evaluateWith(p, args, limit, nil)
}

func evaluateWith(p *Program, args []Value, limit *int, answer func(Answer) Value) (Execution, error) {
	if err := Validate(p); err != nil {
		return Execution{}, err
	}
	return evaluateValid(p, args, limit, answer)
}

func evaluateValid(p *Program, args []Value, limit *int, answer func(Answer) Value) (Execution, error) {
	if len(args) != len(p.Inputs) {
		return Execution{}, fmt.Errorf("got %d arguments, want %d", len(args), len(p.Inputs))
	}
	sig := p.signature()
	for i := range p.Inputs {
		t := sig.input(i).semanticType
		if !p.validArgument(t, args[i]) {
			return Execution{}, fmt.Errorf("argument %d is not a %s: %w", i, t.id, ErrInvalid)
		}
	}
	if p.HasStorage() {
		var site FaultSite
		values, err := evalStorage(p, args, limit, &site)
		return p.exit(site, values, err)
	}
	fuel := defaultFuel(p, args)
	if limit != nil {
		fuel = uint64(*limit)
	}
	return (&frame{p: p, args: args, fuel: &fuel, answer: answer, depth: recursionDepth(p, args), work: new(int)}).invoke()
}

func (p *Program) validArgument(t semanticType, a Value) bool {
	if r, ok := p.Records[t.id]; ok {
		if r.Linked {
			return p.validNode(t.id, a)
		}
		if a.Word != 0 || a.Slice != nil || len(a.Fields) != len(r.Fields) {
			return false
		}
		for i, f := range r.Fields {
			if !p.validArgument(p.resolveType(f.Type), a.Fields[i]) || f.Name == "_" && !p.zeroValue(f.Type, a.Fields[i]) {
				return false
			}
		}
		return true
	}
	bits := p.Bits
	if elem, ok := listElem(t.id); ok {
		if a.Word != 0 || a.Slice != nil || uint64(len(a.Fields)) >= uint64(1)<<(bits-1) {
			return false
		}
		et := p.resolveType(elem)
		return !slices.ContainsFunc(a.Fields, func(x Value) bool { return !p.validArgument(et, x) })
	}
	if key, elem, ok := mapType(t.id); ok {
		if a.Word != 0 || a.Slice != nil || uint64(len(a.Fields)) >= uint64(1)<<(bits-1) {
			return false
		}
		kt, et := p.resolveType(key), p.resolveType(elem)
		return !slices.ContainsFunc(a.Fields, func(x Value) bool {
			return x.Word != 0 || x.Slice != nil || len(x.Fields) != 2 || !p.validArgument(kt, x.Fields[0]) || !p.validArgument(et, x.Fields[1])
		})
	}
	if c, ok := collectionType(t.id); ok {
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
	return a.Slice == nil && a.Fields == nil && t.narrow(a.Word) == a.Word && (t.id != "float32" || a.Word>>32 == 0) && (t.id != "bool" || a.Word <= 1)
}

// zero is the zero value of type t.
func (p *Program) zero(t string) Value {
	if r, ok := p.Records[t]; ok {
		if r.Linked {
			return Value{Fields: make([]Value, 1)}
		}
		v := Value{Fields: make([]Value, len(r.Fields))}
		for i, f := range r.Fields {
			v.Fields[i] = p.zero(f.Type)
		}
		return v
	}
	if c, ok := collectionType(t); ok {
		return Value{Slice: make([]uint64, max(c.length, 0))}
	}
	return Value{}
}

// zeroValue expects a valid argument of type t.
func (p *Program) zeroValue(t string, v Value) bool {
	if v.Word != 0 || !isArray(t) && len(v.Slice) != 0 || slices.ContainsFunc(v.Slice, func(x uint64) bool { return x != 0 }) {
		return false
	}
	if p.Records[t].Linked {
		return len(v.Fields) == 1
	}
	for i, f := range v.Fields {
		if !p.zeroValue(p.Records[t].Fields[i].Type, f) {
			return false
		}
	}
	return true
}

// zeroOf returns the zero value of type t.
func (p *Program) zeroOf(t string) Value {
	if r, ok := p.Records[t]; ok {
		if r.Linked {
			return Value{Fields: make([]Value, 1)}
		}
		v := Value{Fields: make([]Value, len(r.Fields))}
		for i, f := range r.Fields {
			v.Fields[i] = p.zeroOf(f.Type)
		}
		return v
	}
	if c, ok := collectionType(t); ok && c.length >= 0 {
		return Value{Slice: make([]uint64, c.length)}
	}
	return Value{}
}

// Snapshots describe Go values. Keep their host-side field arrays independent
// even when two views denote the same object or a copy retained nested fields.
func cloneSnapshot(v Value) Value {
	v.Fields = slices.Clone(v.Fields)
	for i, x := range v.Fields {
		v.Fields[i] = cloneSnapshot(x)
		v.Fields[i].Slice = slices.Clone(x.Slice)
	}
	return v
}

// Comparable values contain only words, arrays, strings and records of them.
func equalValue(x, y Value) bool {
	return x.Word == y.Word && slices.Equal(x.Slice, y.Slice) && slices.EqualFunc(x.Fields, y.Fields, equalValue)
}

type frame struct {
	p                   *Program
	args, slots, params []Value
	// A checked expression can also appear in a branch or a return.
	// Reuse the original value until the next simultaneous slot update.
	cache   map[*Expr]Value
	effects map[int]Value
	depth   uint64
	fuel    *uint64
	budget  uint64 // the fuel at the start of the call
	work    *int   // how many times functions called themselves so far
	answer  func(Answer) Value
}

// A bounded repair pass can scan the window in both directions.
// The contract proof must establish sufficiency of this budget.
const scanFuelFactor = 20

const maxSelfCalls = 1 << 20

func defaultFuel(p *Program, args []Value) uint64 {
	// General control flow has no inferred length bound. Use the same
	// finite exploration budget as scalar loops, even for a slice input.
	if p.takesFuel() || p.sharedCallee() != nil {
		return 256
	}
	for i, t := range p.Inputs {
		if isSlice(t) {
			visits := uint64(len(args[i].Slice)) + 1
			if threeCursorLoop(p) || generalWindow(p) {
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
	if p.Recursive && !p.OwnFuel {
		return uint64(len(args[0].Slice)) + 1
	}
	return 0
}

func (f *frame) invoke() (Execution, error) {
	p := f.p
	var pos cursor
	if p.callsItself() && *f.fuel == 0 || p.Recursive && !p.OwnFuel && f.depth == 0 {
		return p.exit(pos.site(p, "call", 0), nil, ErrFuel)
	}
	f.cache = make(map[*Expr]Value)
	f.budget = *f.fuel
	n := p.Entry
	for {
		// Partial operations must execute even if their results are unused.
		// Checks in untaken branches are not evaluated.
		for i, e := range n.Checks {
			if _, err := f.expr(e); err != nil {
				return f.checkFailure(n, i, pos.site(p, e.Op, i), err)
			}
		}
		switch n.Kind {
		case "panic", "nilFault":
			r, _ := p.exit(pos.site(p, n.Kind, len(n.Checks)), nil, ErrPanic)
			if p.FailureState || n.Kind == "nilFault" {
				return f.failure(n.Values, r)
			}
			return r, nil
		case "branch":
			cond, err := f.expr(n.Cond)
			if err != nil {
				return Execution{}, err
			}
			if cond.Word != 0 {
				pos.branch(true)
				n = n.Yes
			} else {
				pos.branch(false)
				n = n.No
			}
		case "return", "next", "jump":
			vs, err := f.values(n.Values)
			if err != nil {
				return Execution{}, err
			}
			if n.Kind == "jump" {
				pos.jump(n.Target)
				f.params = vs
				clear(f.cache)
				n = p.Blocks[n.Target-1].Body
				continue
			}
			if n.Kind == "return" {
				sig := p.signature()
				for i := range p.Results {
					b := sig.result(i)
					if b.role.access() == sharedSnapshot {
						vs[i] = cloneSnapshot(vs[i])
					}
					if b.id == "string" || isArray(b.id) || b.role == writeSlice {
						vs[i].Slice = slices.Clone(vs[i].Slice)
					}
				}
				var site FaultSite
				if p.HasUnwind() && vs[0].Word != 0 {
					site = pos.site(p, "panic", len(n.Checks))
				}
				return p.exit(site, vs, nil)
			}
			if *f.fuel == 0 {
				return p.exit(pos.site(p, "next", len(n.Checks)), nil, ErrFuel)
			}
			*f.fuel--
			pos.next()
			f.slots = vs
			clear(f.cache)
			clear(f.effects)
			n = p.Step
		default:
			return Execution{}, ErrInvalid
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

// Every typed call binds parameters and environment in the validated
// input order. A successful return fills one effect site (including all
// tuple components). A fault unwinds instead of resuming that site.
//
// A function that calls itself twice needs much more time than fuel.
func (f *frame) call(op operation) (Value, error) {
	args, err := f.values(op.Args)
	if err != nil {
		return Value{}, err
	}
	q := f.p.callee(op.ID)
	child := frame{p: q, args: args, fuel: f.fuel, answer: f.answer, depth: recursionDepth(q, args), work: f.work}
	if op.ID == selfCallee {
		child.depth = f.depth - 1
	}
	if f.p.OwnFuel {
		own := f.budget
		if op.ID == selfCallee {
			own-- // invoke found some.
			if *f.work++; *f.work > maxSelfCalls {
				return Value{}, ErrFuel
			}
		}
		child.fuel = &own
	}
	if q.Step != nil && !q.genericLoop() {
		legacy := defaultFuel(q, args)
		child.fuel = &legacy
	}
	observed, err := child.invoke()
	if err != nil {
		return Value{}, err
	}
	if observed.Status != Returned {
		return Value{}, &callFailure{observed}
	}
	results := append(observed.Results, observed.PostState...)
	if len(results) == 1 {
		return results[0], nil
	}
	return Value{Fields: results}, nil
}

func (f *frame) expr(e *Expr) (Value, error) {
	switch e.Op {
	case "arg":
		return f.args[e.ID], nil
	case "param":
		return f.params[e.ID], nil
	case "slot":
		return f.slots[e.ID], nil
	}
	op := f.p.operation(e)
	if op.site >= 0 {
		if v, ok := f.effects[op.site]; ok {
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
		var err error
		v, err = f.call(op)
		if err != nil {
			return Value{}, err
		}
	case sortedList:
		return f.sort(e)
	case "byte-copy":
		// Converted bytes are immutable within this model. Return boundaries
		// already copy strings and writable slice results are disallowed.
		return f.expr(e.Args[0])
	case "make":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		n := int64(args[0].Word)
		if n < 0 || n > int64(args[1].Word) {
			return Value{}, ErrBounds
		}
		if n > 1<<24 {
			return Value{}, fmt.Errorf("slice length exceeds evaluator limit: %w", ErrInvalid)
		}
		if isList(e.Type) {
			v.Fields = slices.Repeat([]Value{f.p.zeroOf(sequenceElem(e.Type))}, int(n))
		} else {
			v.Slice = make([]uint64, n)
		}
	case "list":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		if isList(e.Type) {
			v.Fields = args
			break
		}
		for _, a := range args {
			v.Slice = append(v.Slice, a.Word)
		}
	case "append":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		if len(args[0].Slice)+len(args[0].Fields) > 1<<24-len(args[1].Slice)-len(args[1].Fields) {
			return Value{}, fmt.Errorf("slice length exceeds evaluator limit: %w", ErrInvalid)
		}
		if isList(e.Type) {
			v.Fields = slices.Concat(args[0].Fields, args[1].Fields)
		} else {
			v.Slice = slices.Concat(args[0].Slice, args[1].Slice)
		}
	case worldOp:
		w, err := f.expr(e.Args[0])
		if err != nil {
			return Value{}, err
		}
		v.Slice = append(worldPrefix(e.ID), w.Slice...)
	case steadyOp:
		v.Slice = steadyPrefix(e.ID)
		for _, a := range e.Args {
			x, err := f.expr(a)
			if err != nil {
				return Value{}, err
			}
			v.Slice = append(v.Slice, x.Slice...)
		}
	case answerOp, timePartOp:
		w, err := f.expr(e.Args[0])
		if err != nil {
			return Value{}, err
		}
		if f.answer == nil {
			return Value{}, fmt.Errorf("%w: %s", ErrUnknownCall, e.Value)
		}
		v = f.answer(Answer{Call: e.Value, Key: w.Slice, Part: e.ID, Type: e.Type})
		if !f.p.validArgument(f.p.resolveType(e.Type), v) {
			return Value{}, fmt.Errorf("answer of %s is not a %s: %w", e.Value, e.Type, ErrInvalid)
		}
	case digestOp:
		x, err := f.expr(e.Args[0])
		if err != nil {
			return Value{}, err
		}
		v.Slice = digest(x.Slice)
	case arrayBytes:
		return f.expr(e.Args[0])
	case decimalText, paddedText:
		x, err := f.expr(e.Args[0])
		if err != nil {
			return Value{}, err
		}
		v.Slice = decimalDigits(e.Args[0].Type, f.p.Bits, x.Word)
		if e.Op == paddedText {
			v.Slice = padded(v.Slice, e.Value, e.ID)
		}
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
		if lo > hi || hi > uint64(len(args[0].Slice)+len(args[0].Fields)) {
			return Value{}, ErrBounds
		}
		if isList(e.Type) {
			v.Fields = args[0].Fields[lo:hi]
		} else {
			v.Slice = args[0].Slice[lo:hi]
		}
	case "put":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		i := args[1].Word
		if i >= uint64(len(args[0].Slice)+len(args[0].Fields)) {
			return Value{}, ErrBounds
		}
		if isList(e.Type) {
			v.Fields = slices.Clone(args[0].Fields)
			v.Fields[i] = args[2]
		} else {
			v.Slice = slices.Clone(args[0].Slice)
			v.Slice[i] = args[2].Word
		}
	case "lookup":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v = args[len(args)-1]
		for i := 1; i+1 < len(args); i += 2 {
			if equalValue(args[0], args[i]) {
				v = args[i+1]
				break
			}
		}
	case "map-entry":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v.Fields = append([]Value{{Fields: args[:2:2]}}, args[2].Fields...)
	case "map-delete":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v.Fields = slices.DeleteFunc(slices.Clone(args[0].Fields), func(entry Value) bool { return equalValue(entry.Fields[0], args[1]) })
	case mapUnion:
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v.Fields = slices.Concat(args[0].Fields, args[1].Fields)
	case mapList, mapValues:
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		list := mapKeys(args[0])
		if e.Op == mapValues {
			for i, k := range list {
				at := slices.IndexFunc(args[0].Fields, func(entry Value) bool { return equalValue(entry.Fields[0], k) })
				list[i] = args[0].Fields[at].Fields[1]
			}
		}
		if isList(e.Type) {
			v.Fields = list
			break
		}
		for _, x := range list {
			v.Slice = append(v.Slice, x.Word)
		}
	case "map-key":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		v = f.p.zero(e.Type)
		if keys := mapKeys(args[0]); args[1].Word < uint64(len(keys)) {
			v = keys[args[1].Word]
		}
	case "map-get", "map-has":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		i := slices.IndexFunc(args[0].Fields, func(entry Value) bool { return equalValue(entry.Fields[0], args[1]) })
		switch {
		case e.Op == "map-has":
			v.Word = boolWord(i >= 0)
		case i >= 0:
			v = args[0].Fields[i].Fields[1]
		default:
			v = f.p.zero(e.Type)
		}
	case "zero-array":
		c, _ := collectionType(e.Type)
		v.Slice = make([]uint64, c.length)
	case "store":
		args, err := f.values(e.Args)
		if err != nil {
			return Value{}, err
		}
		updated, err := sequence(args[0].Slice).store(args[1].Word, args[2].Word)
		if err != nil {
			return Value{}, err
		}
		v.Slice = updated.cells
	default:
		if e.Op == "const" && f.p.Records[e.Type].Linked {
			v = f.p.zero(e.Type) // nil
			break
		}
		if e.Op == "const" && e.Type == "string" {
			raw, _ := hex.DecodeString(e.Value)
			v.Slice = make([]uint64, len(raw))
			for i, x := range raw {
				v.Slice[i] = uint64(x)
			}
			break
		}
		if e.Op == "read" && isList(e.Args[0].Type) {
			args, err := f.values(e.Args)
			if err != nil {
				return Value{}, err
			}
			if args[1].Word >= uint64(len(args[0].Fields)) {
				return Value{}, ErrBounds
			}
			v = args[0].Fields[args[1].Word]
			break
		}
		w, err := f.word(op)
		if err != nil {
			return Value{}, err
		}
		v = Value{Word: op.result.narrow(w)}
	}
	if op.site >= 0 {
		if f.effects == nil {
			f.effects = make(map[int]Value)
		}
		f.effects[op.site] = v
	} else {
		f.cache[e] = v
	}
	return v, nil
}

// Applying the output width on every operation also preserves the bits
// in int -> uint -> int conversions after signed midpoint addition.
func narrow(w uint64, typ string, bits int) uint64 {
	return goInteger(typ, bits).narrow(w)
}

func (d integerDomain) narrow(w uint64) uint64 {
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

func (f *frame) word(e operation) (uint64, error) {
	switch e.Op {
	case "const":
		if e.result.signed {
			n, err := strconv.ParseInt(e.Value, 10, e.result.width)
			return uint64(n), err
		}
		if isSequence(e.Type) || isMap(e.Type) {
			return 0, nil
		}
		switch e.Type {
		case "bool", errorFlag, dependencyFlag:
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
		if isList(e.Args[0].Type) {
			return uint64(len(a.Fields)), nil
		}
		if isMap(e.Args[0].Type) {
			return uint64(len(mapKeys(a))), nil
		}
		return uint64(len(a.Slice)), nil
	case "!":
		return 1 - x, nil
	case "complement":
		return ^x, nil
	case "convert":
		if src := e.Args[0].Type; convertsToFloat(src, e.Type, f.p.Bits) {
			return convertFloat(src, e.Type, x, e.operand(0).semanticType.signed), nil
		}
		return x, nil
	case "truncate":
		return truncateFloat(e.Args[0].Type, x, goInteger(e.Type, f.p.Bits))
	case "float-bits":
		return x, nil
	case "float-floor", "float-ceil", "float-trunc", "float-round":
		return wholeNumber(e.Op, x), nil
	case "float-negate":
		return x ^ 1<<(floatWidth(e.Type)-1), nil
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
	if asksZone(e.Op) {
		return answerZone(e.Op, x, y)
	}
	if e.Op == textSearch {
		return indexText(a.Slice, b.Slice), nil
	}
	if byteSearch(e.Op) {
		return searchBytes(e.Op, a.Slice, y), nil
	}
	if floatArithmetic(e.Expr) || floatOrders(e.Op) {
		return calculateFloats(e.Op, e.Type, x, y), nil
	}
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
	if _, ok := f.p.Records[e.Args[0].Type]; ok || isArray(e.Args[0].Type) && (e.Op == "==" || e.Op == "!=") {
		return boolWord(equalValue(a, b) == (e.Op == "==")), nil
	}
	signed := e.operand(0).signed
	switch e.Op {
	case "read":
		return sequence(a.Slice).read(y)
	case "+":
		return x + y, nil
	case "-":
		return x - y, nil
	case "*":
		return x * y, nil
	case "/", "%":
		if y == 0 {
			return 0, ErrDivideByZero
		}
		if e.Op == "/" {
			if signed {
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
		if e.operand(1).signed && int64(y) < 0 {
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
	if float(e.Args[0].Type) {
		return compareFloats(e.Op, e.Args[0].Type, x, y)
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
