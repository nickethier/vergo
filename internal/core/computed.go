package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// strings.TrimLeft(s, "0123456789") first calls makeASCIISet, which turns the
// characters into an array of flags. For constant characters, that array is the
// same at every call, so Vergo runs the function once while it translates, and
// treats the result like a fixed table of the package. evaluate follows the SSA
// of the function. It gives up on anything but numbers, Booleans, strings and
// local arrays of them.

const (
	maxComputedSteps = 1 << 14
	maxComputedArray = 1024
)

// evaluate returns the results of f for constant arguments, or nil if it cannot
// find them, also when f would panic.
func (g *graph) evaluate(f *ssa.Function, args []constant.Value) []*data {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Parent() != nil || f.Signature.Recv() != nil || f.Signature.Variadic() ||
		f.Signature.TypeParams().Len() != 0 || !returnsArray(f.Signature) || slices.Contains(args, nil) {
		return nil
	}
	key := f.String()
	for _, a := range args {
		key += " " + a.Kind().String() + ":" + a.ExactString()
	}
	if out, ok := g.errors.computed[key]; ok {
		return out
	}
	buildPackage(f.Pkg)
	var out []*data
	if len(f.Blocks) != 0 && len(args) == len(f.Params) {
		e := evaluation{bits: g.bits, values: map[ssa.Value]constant.Value{}, arrays: map[ssa.Value]*data{}, cells: map[*ssa.IndexAddr]int{}}
		for i, a := range args {
			e.values[f.Params[i]] = a
		}
		out = e.run(f)
	}
	g.errors.computed[key] = out
	return out
}

// returnsArray limits evaluate to functions that have no other model, so it
// changes no result that a loop in the model computes.
func returnsArray(sig *types.Signature) bool {
	for v := range sig.Results().Variables() {
		if smallArray(v.Type()) {
			return true
		}
	}
	return false
}

func smallArray(t types.Type) bool {
	a, ok := t.Underlying().(*types.Array)
	if !ok || a.Len() > maxComputedArray {
		return false
	}
	b, ok := a.Elem().Underlying().(*types.Basic)
	return ok && b.Info()&(types.IsInteger|types.IsBoolean) != 0
}

type evaluation struct {
	bits   int
	values map[ssa.Value]constant.Value
	arrays map[ssa.Value]*data // the contents of a local array, or an array value
	cells  map[*ssa.IndexAddr]int
}

func (e *evaluation) run(f *ssa.Function) []*data {
	var from *ssa.BasicBlock
	b := f.Blocks[0]
	for steps := 0; ; {
		// The phis of a block read their operands together.
		next := map[ssa.Value]constant.Value{}
		for _, inst := range b.Instrs {
			phi, ok := inst.(*ssa.Phi)
			if !ok {
				break
			}
			c := e.value(phi.Edges[slices.Index(b.Preds, from)])
			if c == nil {
				return nil
			}
			next[phi] = c
		}
		maps.Copy(e.values, next)
		for _, inst := range b.Instrs[len(next):] {
			if steps++; steps > maxComputedSteps {
				return nil
			}
			switch x := inst.(type) {
			case *ssa.DebugRef:
			case *ssa.Jump:
				from, b = b, b.Succs[0]
			case *ssa.If:
				c := e.value(x.Cond)
				if c == nil {
					return nil
				}
				from = b
				if constant.BoolVal(c) {
					b = b.Succs[0]
				} else {
					b = b.Succs[1]
				}
			case *ssa.Return:
				var out []*data
				for _, r := range x.Results {
					d := e.arrays[r]
					if c := e.value(r); d == nil && c != nil {
						d = constantData(c, r.Type())
					}
					if d == nil {
						return nil
					}
					out = append(out, d)
				}
				return out
			default:
				if !e.instruction(inst) {
					return nil
				}
			}
		}
	}
}

func (e *evaluation) value(v ssa.Value) constant.Value {
	if c, ok := v.(*ssa.Const); ok {
		if b, ok := c.Type().Underlying().(*types.Basic); ok && c.Value != nil && b.Info()&types.IsInteger != 0 {
			return constant.ToInt(c.Value)
		}
		return c.Value
	}
	return e.values[v]
}

func (e *evaluation) instruction(inst ssa.Instruction) bool {
	switch x := inst.(type) {
	case *ssa.Alloc:
		if !smallArray(derefType(x.Type())) {
			return false
		}
		e.arrays[x] = zeroData(derefType(x.Type()))
		return true
	case *ssa.IndexAddr:
		d := e.arrays[x.X]
		if _, local := x.X.(*ssa.Alloc); !local || d == nil {
			return false
		}
		i := e.value(x.Index)
		if i == nil {
			return false
		}
		n, exact := constant.Int64Val(i)
		e.cells[x] = int(n)
		return exact && n >= 0 && n < d.length
	case *ssa.Store:
		if a, ok := x.Addr.(*ssa.Alloc); ok && e.arrays[a] != nil && e.arrays[x.Val] != nil {
			e.arrays[a] = e.arrays[x.Val].copied()
			return true
		}
		cell, ok := x.Addr.(*ssa.IndexAddr)
		c := e.value(x.Val)
		if !ok || c == nil {
			return false
		}
		d := e.arrays[cell.X]
		if d.parts == nil {
			d.parts = map[int]*data{}
		}
		d.parts[e.cells[cell]], d.set = constantData(c, x.Val.Type()), true
		return true
	}
	v, ok := inst.(ssa.Value)
	if !ok {
		return false
	}
	if load, ok := inst.(*ssa.UnOp); ok && load.Op == token.MUL {
		if from, ok := load.X.(*ssa.Alloc); ok && e.arrays[from] != nil {
			e.arrays[v] = e.arrays[from].copied()
			return true
		}
	}
	c := e.compute(inst)
	e.values[v] = c
	return c != nil
}

func (d *data) copied() *data {
	out := *d
	out.listed = nil
	out.parts = maps.Clone(d.parts)
	return &out
}

func (e *evaluation) compute(inst ssa.Instruction) constant.Value {
	switch x := inst.(type) {
	case *ssa.UnOp:
		if cell, ok := x.X.(*ssa.IndexAddr); ok && x.Op == token.MUL {
			part := e.arrays[cell.X].part(e.cells[cell])
			switch {
			case part.value != nil:
				return part.value
			case isBoolean(part.typ):
				return constant.MakeBool(false)
			}
			return constant.MakeInt64(0)
		}
		if c := e.value(x.X); c != nil && x.Op == token.NOT {
			return constant.UnaryOp(token.NOT, c, 0)
		}
	case *ssa.Call:
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "len" {
			if s := e.value(x.Call.Args[0]); s != nil && s.Kind() == constant.String {
				return constant.MakeInt64(int64(len(constant.StringVal(s))))
			}
		}
	case *ssa.Index:
		s, i := e.value(x.X), e.value(x.Index)
		if s != nil && i != nil && s.Kind() == constant.String {
			if n, exact := constant.Int64Val(i); exact && n >= 0 && n < int64(len(constant.StringVal(s))) {
				return constant.MakeInt64(int64(constant.StringVal(s)[n]))
			}
		}
	case *ssa.Convert:
		if c := e.value(x.X); c != nil && c.Kind() == constant.Int {
			return e.wrap(x.Type(), c)
		}
	case *ssa.BinOp:
		a, b := e.value(x.X), e.value(x.Y)
		if a == nil || b == nil || a.Kind() != b.Kind() {
			return nil
		}
		switch x.Op {
		case token.EQL, token.NEQ:
			return constant.MakeBool(constant.Compare(a, x.Op, b))
		}
		if a.Kind() != constant.Int {
			return nil
		}
		switch x.Op {
		case token.LSS, token.LEQ, token.GTR, token.GEQ:
			return constant.MakeBool(constant.Compare(a, x.Op, b))
		case token.ADD, token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
			return e.wrap(x.Type(), constant.BinaryOp(a, x.Op, b))
		case token.QUO, token.REM:
			if constant.Sign(b) == 0 {
				return nil
			}
			op := x.Op
			if op == token.QUO {
				op = token.QUO_ASSIGN // This is integer division.
			}
			return e.wrap(x.Type(), constant.BinaryOp(a, op, b))
		case token.SHL, token.SHR:
			if n, exact := constant.Uint64Val(b); exact && n < 64 {
				return e.wrap(x.Type(), constant.Shift(a, x.Op, uint(n)))
			}
		}
	}
	return nil
}

func isBoolean(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// wrap reduces c to the integer type t as Go does.
func (e *evaluation) wrap(t types.Type, c constant.Value) constant.Value {
	d := goInteger(primitive(t), e.bits)
	if d.width == 0 {
		return nil
	}
	size := constant.Shift(constant.MakeInt64(1), token.SHL, uint(d.width))
	c = constant.BinaryOp(c, token.REM, size)
	if constant.Sign(c) < 0 {
		c = constant.BinaryOp(c, token.ADD, size)
	}
	if d.signed && constant.BitLen(c) == d.width {
		c = constant.BinaryOp(c, token.SUB, size)
	}
	return c
}

// computedCall returns the results of a call that evaluate can follow.
func (g *graph) computedCall(c *ssa.Call) []*data {
	f := c.Call.StaticCallee()
	if f == nil || !returnsArray(f.Signature) {
		return nil
	}
	args := make([]constant.Value, len(c.Call.Args))
	for i, a := range c.Call.Args {
		args[i] = g.staticConstant(a)
	}
	return g.evaluate(f, args)
}

func (g *graph) computedResult(v ssa.Value) *data {
	switch x := v.(type) {
	case *ssa.Extract:
		if c, ok := x.Tuple.(*ssa.Call); ok {
			if out := g.computedCall(c); out != nil {
				return out[x.Index]
			}
		}
	case *ssa.Call:
		if out := g.computedCall(x); len(out) == 1 {
			return out[0]
		}
	}
	return nil
}

// computedLocal returns the contents of a local array that gets one computed
// value, before anything reads it. No other function keeps or writes it.
func (g *graph) computedLocal(a *ssa.Alloc) *data {
	if !smallArray(derefType(a.Type())) {
		return nil
	}
	store := onlyStore(a)
	if store == nil {
		return nil
	}
	for _, ref := range *a.Referrers() {
		if ref != store && !comesBefore(store, ref) {
			return nil
		}
	}
	if !readsAddress(a, store, 0) {
		return nil
	}
	return g.computedResult(store.Val)
}

func onlyStore(a *ssa.Alloc) *ssa.Store {
	var store *ssa.Store
	for _, ref := range *a.Referrers() {
		if s, ok := ref.(*ssa.Store); ok {
			if s.Addr != a || store != nil {
				return nil
			}
			store = s
		}
	}
	return store
}

// comesBefore reports whether every path to b runs a first.
func comesBefore(a, b ssa.Instruction) bool {
	if a.Block() != b.Block() {
		return a.Block().Dominates(b.Block())
	}
	return slices.Index(a.Block().Instrs, a) < slices.Index(b.Block().Instrs, b)
}

// readsAddress reports whether the address of an array is used only to read it,
// also in the functions that get it, except by skip.
func readsAddress(addr ssa.Value, skip ssa.Instruction, depth int) bool {
	for _, ref := range *addr.Referrers() {
		if ref == skip {
			continue
		}
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.IndexAddr:
			if x.X != addr || !onlyLoads(x) {
				return false
			}
		case *ssa.Call:
			f := x.Call.StaticCallee()
			if f == nil || f.Pkg == nil || f.Parent() != nil || f.Signature.TypeParams().Len() != 0 || depth > 8 {
				return false
			}
			buildPackage(f.Pkg)
			if len(f.Blocks) == 0 || len(f.Params) != len(x.Call.Args) {
				return false
			}
			for i, a := range x.Call.Args {
				if a == addr && !readsAddress(f.Params[i], nil, depth+1) {
					return false
				}
			}
		default:
			return false
		}
	}
	return true
}

// computesArray reports whether f, or a function that it calls, computes an
// array from the fixed arguments. Its model then holds only for them.
func (g *graph) computesArray(f *ssa.Function, fixed []*Expr, depth int) bool {
	if f == nil || f.Pkg == nil || f.Synthetic != "" || f.Signature.Recv() != nil || f.Signature.Variadic() ||
		f.Signature.TypeParams().Len() != 0 || depth > 8 || !slices.ContainsFunc(fixed, func(e *Expr) bool { return e != nil }) {
		return false
	}
	buildPackage(f.Pkg)
	if len(f.Blocks) == 0 || len(fixed) != len(f.Params) {
		return false
	}
	fold := foldFunction(f, fixed, nil)
	for b := range fold.reachable {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok {
				continue
			}
			callee, args := c.Call.StaticCallee(), fold.constants(&c.Call)
			if callee == nil {
				continue
			}
			if returnsArray(callee.Signature) {
				values := make([]constant.Value, len(args))
				for i, a := range args {
					if a != nil {
						values[i] = constantValue(a)
					}
				}
				if g.evaluate(callee, values) != nil {
					return true
				}
			} else if g.computesArray(callee, args, depth+1) {
				return true
			}
		}
	}
	return false
}

// computedStep reports whether inst only computes or fills an array whose
// contents the model already has.
func (l *lowering) computedStep(inst ssa.Instruction) bool {
	switch x := inst.(type) {
	case *ssa.Call:
		return l.computedCall(x) != nil
	case *ssa.Alloc:
		return l.computedLocal(x) != nil
	case *ssa.Extract:
		d := l.computedResult(x)
		return d != nil && strings.HasPrefix(d.typ.Underlying().String(), "[")
	case *ssa.Store:
		a, ok := x.Addr.(*ssa.Alloc)
		return ok && l.computedLocal(a) != nil
	}
	return false
}
