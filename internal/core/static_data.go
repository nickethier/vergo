package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// The unicode package keeps its tables in variables such as White_Space, which
// point to a struct with slices of ranges, and passes them on to the functions
// that search them. A function that gets such a pointer or slice has a separate
// model for that table, without a parameter for it.

// staticArg is an argument whose memory is fixed, and the package variables
// that it comes from.
type staticArg struct {
	value *data
	from  []*ssa.Global
}

// key describes the value. Arguments with the same key share a model, so it has
// to tell any two values apart. The String method of a constant shortens long
// strings and rounds floating-point numbers.
func (d *data) key() string {
	var s strings.Builder
	d.writeKey(&s)
	return s.String()
}

// dataKey returns a short name for d.key(). A table can have thousands of
// entries, and a function can pass it on in many places. If fixed is set, d comes
// from a package variable, whose value does not change any more.
func (e *errorSources) dataKey(d *data, fixed bool) string {
	if name, ok := e.code.own.data[d]; ok && fixed {
		return name
	}
	names := e.code.shared.names
	key := d.key()
	name, ok := names[key]
	if !ok {
		name = "#" + strconv.Itoa(len(names))
		names[key] = name
	}
	if fixed {
		e.code.own.data[d] = name
	}
	return name
}

func (d *data) writeKey(s *strings.Builder) {
	fmt.Fprintf(s, "%s/%s/%t/%t/%t/%d{", d.typ, exactKey(d.value), d.opaque, d.err, d.set, d.length)
	if d.origin != nil {
		fmt.Fprintf(s, "%p %p ", d.origin.variable, d.origin.made)
	}
	for _, i := range slices.Sorted(maps.Keys(d.parts)) {
		s.WriteString(strconv.Itoa(i))
		s.WriteByte(':')
		d.parts[i].writeKey(s)
		s.WriteByte(' ')
	}
	for _, k := range d.keys {
		s.WriteString(exactKey(k.Value))
		s.WriteByte(' ')
	}
	for _, k := range d.tuples {
		k.writeKey(s)
		s.WriteByte(' ')
	}
	s.WriteByte('}')
}

func exactKey(v constant.Value) string {
	if v == nil {
		return "zero"
	}
	return v.Kind().String() + " " + v.ExactString()
}

// target is the memory that a pointer from a package variable leads to.
func (d *data) target() *data {
	t := derefType(d.typ)
	if d.opaque || !d.set || d.parts[0] == nil {
		return opaqueData(t)
	}
	return d.parts[0]
}

// pointerVariable reads the declaration of a variable that points to a new
// struct, or that copies such a pointer or a slice from another variable.
func (g *graph) pointerVariable(v *ssa.Global, stored ssa.Value) (value *data, problem string) {
	t := derefType(v.Type())
	if s, ok := t.Underlying().(*types.Slice); ok {
		// Two variables can share the elements if no function writes them.
		if x, ok := stored.(*ssa.UnOp); ok && x.Op == token.MUL {
			if from, ok := x.X.(*ssa.Global); ok && from != v && from.Pkg == v.Pkg && types.Identical(derefType(from.Type()), t) &&
				structPointer(types.NewPointer(s.Elem())) != nil && structWriter(v.Pkg, s.Elem()) == "" {
				return g.variable(from)
			}
		}
		return nil, ""
	}
	if _, ok := t.Underlying().(*types.Pointer); !ok {
		return nil, ""
	}
	switch x := stored.(type) {
	case *ssa.UnOp:
		if from, ok := x.X.(*ssa.Global); ok && x.Op == token.MUL && from != v && from.Pkg == v.Pkg && types.Identical(derefType(from.Type()), t) {
			return g.variable(from)
		}
	case *ssa.Alloc:
		var end ssa.Instruction
		for _, ref := range *x.Referrers() {
			if store, ok := ref.(*ssa.Store); ok && store.Val == x {
				if store.Addr != v || end != nil {
					return nil, ""
				}
				end = store
			}
		}
		if end == nil {
			return nil, ""
		}
		if problem := structWriter(v.Pkg, derefType(t)); problem != "" {
			return nil, problem
		}
		if d := g.errors.order.filled(x, end); d != nil {
			return &data{typ: t, set: true, parts: map[int]*data{0: d}}, ""
		}
	}
	return nil, ""
}

// structWriter explains how pkg could write a struct of type t that a
// declaration built, or an element of a slice in it. It returns "" if no
// function of pkg does. It looks at every
// use of the types involved, so it does not matter which names lead to the
// memory. A struct in a local variable is memory of its own.
func structWriter(pkg *ssa.Package, t types.Type) string {
	var structs []types.Type
	var collect func(t types.Type, element bool) bool
	collect = func(t types.Type, element bool) bool {
		if slices.ContainsFunc(structs, func(s types.Type) bool { return types.Identical(s, t) }) {
			return true
		}
		switch u := t.Underlying().(type) {
		case *types.Basic:
			// A slice of numbers has no type of its own to look for.
			return !element
		case *types.Array:
			return collect(u.Elem(), element)
		case *types.Slice:
			return collect(u.Elem(), true)
		case *types.Struct:
			named, ok := types.Unalias(t).(*types.Named)
			if !ok || named.Obj().Pkg() != pkg.Pkg || named.TypeArgs().Len() != 0 {
				return false
			}
			structs = append(structs, t)
			for f := range u.Fields() {
				if !collect(f.Type(), false) {
					return false
				}
			}
			return true
		}
		return false
	}
	if !collect(t, true) {
		return "it leads to a type whose writes Vergo cannot find"
	}
	// holds reports whether t is one of the structs, or an array of them.
	var holds func(t types.Type) bool
	holds = func(t types.Type) bool {
		if a, ok := t.Underlying().(*types.Array); ok {
			return holds(a.Elem())
		}
		return slices.ContainsFunc(structs, func(s types.Type) bool { return types.Identical(s, t) })
	}
	// leads reports whether a value of type t can lead to such a struct.
	leads := func(t types.Type) bool {
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return holds(u.Elem())
		case *types.Slice:
			return holds(u.Elem())
		}
		return false
	}
	// reaches also looks inside other values. Another package gets no way to such
	// a struct, because its generic code or reflection could write there.
	var reaches func(t types.Type, seen []types.Type) bool
	reaches = func(t types.Type, seen []types.Type) bool {
		if leads(t) {
			return true
		}
		if slices.ContainsFunc(seen, func(s types.Type) bool { return types.Identical(s, t) }) {
			return false
		}
		seen = append(slices.Clone(seen), t)
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return reaches(u.Elem(), seen)
		case *types.Slice:
			return reaches(u.Elem(), seen)
		case *types.Array:
			return reaches(u.Elem(), seen)
		case *types.Chan:
			return reaches(u.Elem(), seen)
		case *types.Map:
			return reaches(u.Key(), seen) || reaches(u.Elem(), seen)
		case *types.Struct:
			for f := range u.Fields() {
				if reaches(f.Type(), seen) {
					return true
				}
			}
		case *types.Tuple:
			for v := range u.Variables() {
				if reaches(v.Type(), seen) {
					return true
				}
			}
		}
		return false
	}
	check := staticCheck{pkg, leads, func(t types.Type) bool { return reaches(t, nil) }}
	start := pkg.Func("init")
	for _, f := range packageFunctions(pkg) {
		problem := changer(f, start) + " can change it"
		if f.Syntax() != nil && f.Synthetic == "" && len(f.Blocks) == 0 && f != start {
			return problem // The SSA builder failed, or the body is in assembly.
		}
		if (f.Parent() != nil || ast.IsExported(f.Name())) && check.reaches(f.Signature.Results()) {
			return problem
		}
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if !check.keeps(inst) {
					return problem
				}
			}
		}
	}
	return ""
}

// staticCheck looks for instructions that could write a fixed struct. A value of
// a type that leads there is a pointer to one or a slice of them.
type staticCheck struct {
	pkg            *ssa.Package
	leads, reaches func(types.Type) bool
}

func (s staticCheck) keeps(inst ssa.Instruction) bool {
	switch x := inst.(type) {
	case *ssa.Store:
		if s.leads(x.Addr.Type()) {
			return ownMemory(x.Addr)
		}
	case *ssa.FieldAddr:
		if s.leads(x.X.Type()) && !s.leads(x.Type()) {
			return onlyLoads(x) || ownMemory(x)
		}
	case *ssa.Call:
		return s.keepsCall(&x.Call)
	case *ssa.Defer:
		return s.keepsCall(&x.Call)
	case *ssa.Go:
		return s.keepsCall(&x.Call)
	case *ssa.MakeInterface:
		return !s.reaches(x.X.Type())
	case *ssa.ChangeType:
		from, ok := x.X.Type().Underlying().(*types.Slice)
		to, slice := x.Type().Underlying().(*types.Slice)
		if ok && slice && types.Identical(from.Elem(), to.Elem()) {
			return true // Both types count as slices of the struct.
		}
		return !s.reaches(x.X.Type()) && !s.reaches(x.Type())
	case *ssa.Convert, *ssa.SliceToArrayPointer, *ssa.MultiConvert, *ssa.Send, *ssa.MakeClosure:
		for _, op := range inst.Operands(nil) {
			if *op != nil && s.reaches((*op).Type()) {
				return false
			}
		}
		if v, ok := inst.(ssa.Value); ok {
			return !s.reaches(v.Type())
		}
	}
	return true
}

func (s staticCheck) keepsCall(c *ssa.CallCommon) bool {
	if !slices.ContainsFunc(c.Args, func(a ssa.Value) bool { return s.reaches(a.Type()) }) {
		return true
	}
	if b, ok := c.Value.(*ssa.Builtin); ok {
		return b.Name() == "len" || b.Name() == "cap" || !slices.ContainsFunc(c.Args, func(a ssa.Value) bool { return s.leads(a.Type()) })
	}
	// The body of another function of the package has the same checks.
	f := c.StaticCallee()
	return f != nil && f.Pkg == s.pkg && f.Origin() == nil && f.Signature.TypeParams().Len() == 0
}

// ownMemory reports whether addr is inside a variable or literal of its own
// function.
func ownMemory(addr ssa.Value) bool {
	for {
		switch x := addr.(type) {
		case *ssa.Alloc:
			return true
		case *ssa.FieldAddr:
			addr = x.X
		case *ssa.IndexAddr:
			addr = x.X
		default:
			return false
		}
	}
}

// onlyLoads reports whether the address of a field is used only to load the
// field or its elements.
func onlyLoads(addr ssa.Value) bool {
	for _, ref := range *addr.Referrers() {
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
		case *ssa.FieldAddr:
			if !onlyLoads(x) {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// staticArgument returns the fixed memory that v leads to, for a pointer or a
// slice that comes from package variables.
func (l *lowering) staticArgument(v ssa.Value) *staticArg {
	switch v.Type().Underlying().(type) {
	case *types.Pointer, *types.Slice:
	default:
		return nil
	}
	if a, ok := v.(*ssa.Alloc); ok {
		if d := l.computedLocal(a); d != nil {
			return &staticArg{&data{typ: v.Type(), set: true, parts: map[int]*data{0: d}}, nil}
		}
	}
	if s := l.statics[v]; s != nil && len(s.from) == 0 {
		return s
	}
	from := l.staticSources(v)
	if len(from) == 0 {
		return nil
	}
	c := l.choice(v)
	if c == nil || c.key != nil || c.other.opaque || !c.other.set || !types.Identical(c.other.typ, v.Type()) {
		return nil
	}
	return &staticArg{c.other, from}
}

// staticSources returns the variables that v is read from, if it is.
func (g *graph) staticSources(v ssa.Value) []*ssa.Global {
	for {
		switch x := v.(type) {
		case *ssa.Global:
			return []*ssa.Global{x}
		case *ssa.Parameter:
			if s := g.statics[x]; s != nil {
				return s.from
			}
			if r := g.refs[x]; r != nil {
				return r.from
			}
			return nil
		case *ssa.Call:
			if r := g.refs[x]; r != nil {
				return r.from
			}
			return nil
		case *ssa.UnOp:
			v = x.X
		case *ssa.FieldAddr:
			v = x.X
		case *ssa.IndexAddr:
			v = x.X
		case *ssa.Slice:
			v = x.X
		default:
			return nil
		}
	}
}

// sliceChoice is a part of a fixed slice between constant bounds.
func (g *graph) sliceChoice(x *ssa.Slice) *choice {
	c := g.choice(x.X)
	if c == nil || c.key != nil || c.other.opaque || x.Max != nil {
		return nil
	}
	d := c.other
	if _, ok := d.typ.Underlying().(*types.Slice); !ok {
		return nil
	}
	low, high := int64(0), d.length
	for _, bound := range []struct {
		v   ssa.Value
		out *int64
	}{{x.Low, &low}, {x.High, &high}} {
		if bound.v == nil {
			continue
		}
		n := g.staticConstant(bound.v)
		if n == nil || n.Kind() != constant.Int {
			return nil
		}
		i, exact := constant.Int64Val(n)
		if !exact {
			return nil
		}
		*bound.out = i
	}
	if low < 0 || low > high || high > d.length {
		return nil
	}
	part := &data{typ: d.typ, set: d.set, cut: d.cut || high < d.length, length: high - low, parts: map[int]*data{}}
	for i, p := range d.parts {
		if int64(i) >= low && int64(i) < high {
			part.parts[i-int(low)] = p
		}
	}
	return &choice{other: part}
}

// staticConstant evaluates a number or Boolean that depends only on constants
// and package variables.
func (g *graph) staticConstant(v ssa.Value) constant.Value {
	small := func(c constant.Value) constant.Value {
		// Every int holds these values, so nothing wraps.
		if n, ok := constant.Int64Val(c); c.Kind() == constant.Int && ok && n > -1<<20 && n < 1<<20 {
			return c
		}
		return nil
	}
	switch x := v.(type) {
	case *ssa.Const:
		return x.Value
	case *ssa.Parameter:
		if fixed := g.fixed[x.Parent()]; fixed != nil {
			if i := slices.Index(x.Parent().Params, x); fixed[i] != nil {
				return constantValue(fixed[i])
			}
		}
	case *ssa.BinOp:
		if b, ok := x.Type().Underlying().(*types.Basic); !ok || b.Kind() != types.Int || x.Op != token.ADD && x.Op != token.SUB {
			return nil
		}
		a, b := g.staticConstant(x.X), g.staticConstant(x.Y)
		if a == nil || b == nil || small(a) == nil || small(b) == nil {
			return nil
		}
		return constant.BinaryOp(a, x.Op, b)
	case *ssa.UnOp, *ssa.Call, *ssa.Extract:
		c := g.choice(v)
		if c == nil || c.key != nil || c.other.opaque {
			return nil
		}
		if c.other.value != nil {
			return c.other.value
		}
		if b, ok := c.other.typ.Underlying().(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
			return constant.MakeInt64(0)
		}
	}
	return nil
}
