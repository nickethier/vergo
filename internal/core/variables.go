package core

import (
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// data is the value that a declaration gives a package variable, or a part of
// it. Only what its declaration spells out is known. A part that the
// declaration computes is opaque: no function can use it, but its neighbors are
// still known.
type data struct {
	typ    types.Type
	value  constant.Value // a number, Boolean or string, or nil for zero
	opaque bool
	err    bool         // a non-nil error
	origin *errorOrigin // where this error comes from
	set    bool         // a nonzero array, struct, slice or map
	cut    bool         // a slice with elements after its end
	length int64
	parts  map[int]*data // fields or elements, or the values of keys, by position
	keys   []*ssa.Const  // the keys of a map
	tuples []*data       // the keys of a map if they are structs, see tupleLookup

	listed *choice // see elements
}

func zeroData(t types.Type) *data {
	d := &data{typ: t}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		d.opaque = u.Info()&(types.IsInteger|types.IsBoolean|types.IsString|types.IsFloat) == 0
	case *types.Array:
		d.length = u.Len()
	case *types.Struct, *types.Slice, *types.Map:
	default:
		d.opaque = !isError(t)
	}
	return d
}

func opaqueData(t types.Type) *data { return &data{typ: t, opaque: true} }

func constantData(v constant.Value, t types.Type) *data { return &data{typ: t, value: v} }

// part returns a field or an element.
func (d *data) part(i int) *data {
	if p := d.parts[i]; p != nil {
		return p
	}
	var t types.Type
	switch u := d.typ.Underlying().(type) {
	case *types.Struct:
		t = u.Field(i).Type()
	case *types.Array:
		t = u.Elem()
	case *types.Slice:
		t = u.Elem()
	}
	if d.opaque {
		return opaqueData(t)
	}
	return zeroData(t)
}

// order gives the position of each instruction in its block. The initializer of
// a package can be one block with a hundred thousand of them.
type order map[ssa.Instruction]int

func (o order) of(inst ssa.Instruction) int {
	if _, ok := o[inst]; !ok {
		for i, x := range inst.Block().Instrs {
			o[x] = i
		}
	}
	return o[inst]
}

// declared reads the value that the initializer of a package stores. Go builds a
// composite literal in memory of its own, and stores its nonzero parts there.
func (o order) declared(val ssa.Value) *data {
	switch x := val.(type) {
	case *ssa.Const:
		if x.Value == nil {
			return zeroData(x.Type())
		}
		d := zeroData(x.Type())
		d.value = x.Value
		return d
	case *ssa.Call:
		if makesError(x) {
			return &data{typ: x.Type(), err: true, origin: &errorOrigin{made: x}}
		}
	case *ssa.UnOp:
		if local, ok := x.X.(*ssa.Alloc); ok && x.Op == token.MUL {
			if d := o.filled(local, x); d != nil {
				return d
			}
		}
	case *ssa.Slice:
		array, ok := x.X.(*ssa.Alloc)
		if !ok || x.Low != nil || x.High != nil || x.Max != nil || !usedOnce(x) {
			break
		}
		if d := o.filled(array, x); d != nil {
			d.typ, d.set = x.Type(), true
			return d
		}
	case *ssa.MakeMap:
		if d := o.filledMap(x); d != nil {
			return d
		}
	}
	return opaqueData(val.Type())
}

// usedOnce reports that nothing but one instruction can reach a new slice or map.
func usedOnce(v ssa.Value) bool {
	n := 0
	for _, ref := range *v.Referrers() {
		if _, debug := ref.(*ssa.DebugRef); !debug {
			n++
		}
	}
	return n == 1
}

// filled collects the stores that build a composite literal in local, which
// only end may use. They all have to come before end, in the same block.
func (o order) filled(local *ssa.Alloc, end ssa.Instruction) *data {
	last := o.of(end)
	var visit func(d *data, addr ssa.Value) bool
	visit = func(d *data, addr ssa.Value) bool {
		inner := func(i int, addr ssa.Value) bool {
			if d.parts[i] == nil {
				if d.parts == nil {
					d.parts = map[int]*data{}
				}
				d.parts[i], d.set = d.part(i), true
			}
			return visit(d.parts[i], addr)
		}
		for _, ref := range *addr.Referrers() {
			if ref == end {
				continue
			}
			switch x := ref.(type) {
			case *ssa.DebugRef:
			case *ssa.IndexAddr:
				i, ok := constantIndex(x.Index)
				if !ok || i >= d.length || !inner(int(i), x) {
					return false
				}
			case *ssa.FieldAddr:
				if !inner(x.Field, x) {
					return false
				}
			case *ssa.Store:
				if x.Addr != addr || x.Block() != end.Block() || o.of(x) > last || d.set {
					return false
				}
				*d = *o.declared(x.Val)
				d.set = true
			default:
				return false
			}
		}
		return true
	}
	d := zeroData(derefType(local.Type()))
	if !visit(d, local) {
		return nil
	}
	return d
}

func unmodeled(t types.Type) bool { return zeroData(t).opaque }

// floatKey reports whether t is a floating-point type. As keys, 0 and -0 are
// equal and NaN is not equal to itself, unlike their bits.
func floatKey(t types.Type) bool { return float(primitive(t)) }

// tuple returns a key that is a struct of constants, or nil. No field can be a
// floating-point number, see floatKey.
func (o order) tuple(key ssa.Value) *data {
	st, ok := key.Type().Underlying().(*types.Struct)
	if !ok || st.NumFields() == 0 {
		return nil
	}
	d := o.declared(key)
	if d.opaque {
		return nil
	}
	for i := range st.NumFields() {
		if f := d.part(i); st.Field(i).Name() == "_" || f.opaque || unmodeled(f.typ) || floatKey(f.typ) || !mapKey(primitive(f.typ)) {
			return nil
		}
	}
	return d
}

func (o order) filledMap(m *ssa.MakeMap) *data {
	d := &data{typ: m.Type(), set: true, parts: map[int]*data{}}
	var end ssa.Instruction
	last := -1
	for _, ref := range *m.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.MapUpdate:
			if x.Map != m && x.Value == m && end == nil {
				end = ref // It is an element of another map.
				continue
			}
			if tuple := o.tuple(x.Key); tuple != nil && x.Map == m && x.Block() == m.Block() && !slices.ContainsFunc(d.tuples, func(k *data) bool { return k.key() == tuple.key() }) {
				last = max(last, o.of(x))
				d.parts[len(d.tuples)] = o.declared(x.Value)
				d.tuples = append(d.tuples, tuple)
				continue
			}
			key, ok := x.Key.(*ssa.Const)
			if x.Map != m || !ok || key.Value == nil || unmodeled(key.Type()) || floatKey(key.Type()) || x.Block() != m.Block() || slices.ContainsFunc(d.keys, func(k *ssa.Const) bool { return constant.Compare(k.Value, token.EQL, key.Value) }) {
				return nil
			}
			last = max(last, o.of(x))
			d.parts[len(d.keys)] = o.declared(x.Value)
			d.keys = append(d.keys, key)
		default:
			if end != nil {
				return nil
			}
			end = ref
		}
	}
	if end == nil || end.Block() != m.Block() || last > o.of(end) {
		return nil
	}
	d.length = int64(len(d.keys) + len(d.tuples))
	return d
}

func constantIndex(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	i, exact := constant.Int64Val(constant.ToInt(c.Value))
	return i, exact && i >= 0
}

// packageVariable is what a package does with one of its variables. The value
// is fixed when only the declaration sets it. Otherwise problem says why not.
type packageVariable struct {
	stored  ssa.Value // by the declaration
	value   *data
	problem string
	shared  bool // The problem is only that its value, a slice, goes elsewhere.
	late    bool // An init function stores it, see lateStore.
}

// variable returns the fixed value of v, or the reason why it has none.
func (g *graph) variable(v *ssa.Global) (*data, string) {
	if v.Pkg == nil {
		return nil, "it belongs to no package"
	}
	all, ok := g.errors.variables[v.Pkg]
	if !ok {
		if all = packageVariables(v.Pkg); all != nil {
			// The builder can still add bodies for another function of a scan.
			g.errors.variables[v.Pkg] = all
		}
	}
	x := all[v]
	if x == nil {
		return nil, "its package could not be read"
	}
	if x.shared {
		if s, ok := derefType(v.Type()).Underlying().(*types.Slice); ok {
			if structPointer(types.NewPointer(s.Elem())) != nil {
				x.problem = structWriter(v.Pkg, s.Elem())
			} else if _, ok := s.Elem().Underlying().(*types.Basic); ok {
				x.problem = g.elementWriter(v)
			}
		}
	}
	x.shared = false
	if x.problem == "" && x.value == nil {
		t := derefType(v.Type())
		switch {
		case x.stored != nil:
			if x.value, x.problem = g.pointerVariable(v, x.stored); x.problem != "" {
				return nil, x.problem
			}
			if x.value == nil && isError(t) {
				d := *g.errorData(x.stored, 0)
				if d.origin != nil && d.origin.variable == nil {
					d.origin = &errorOrigin{variable: v, made: d.origin.made}
				}
				x.value = &d
			} else if x.value == nil {
				x.value = g.errors.order.declared(x.stored)
			}
		case settable(t):
			x.problem = "its declaration does not set it, but a linker flag or an embed directive could"
			return nil, x.problem
		case isError(t):
			x.problem = "its declaration does not set it"
			return nil, x.problem
		default:
			x.value = zeroData(t)
		}
		if x.value.opaque {
			x.problem = "its declaration does not give it a constant"
		}
	}
	if x.problem == "" {
		if by := g.errors.sources.changedBy(v.Object()); by != "" {
			x.problem = "package " + by + " can change it"
		}
	}
	if x.problem != "" {
		return nil, x.problem
	}
	return x.value, ""
}

// lateStore returns the variable that inst, an instruction of package pkg, sets
// if it is an error and every program sets it there before other packages start:
//
//	var Error error
//
//	func init() { Error = errors.Error }
//
// The store is in the first block of an init function, which always runs. Without
// a deferred call, a panic before it would end the program. The caller checks that
// nothing else sets the variable.
func lateStore(inst ssa.Instruction) *ssa.Global {
	store, ok := inst.(*ssa.Store)
	if !ok {
		return nil
	}
	v, ok := store.Addr.(*ssa.Global)
	f := store.Parent()
	if !ok || !isError(derefType(v.Type())) || f.Parent() != nil || !strings.HasPrefix(f.Name(), "init#") || store.Block() != f.Blocks[0] {
		return nil
	}
	for inst := range instructions(f) {
		if _, ok := inst.(*ssa.Defer); ok {
			return nil
		}
	}
	return v
}

// readsEarly reports whether load, which reads variable v, can run before an init
// function has set v. Other packages start after that.
func (g *graph) readsEarly(load ssa.Instruction, v *ssa.Global) bool {
	all := g.errors.variables[v.Pkg]
	return all[v] != nil && all[v].late && load.Parent().Pkg == v.Pkg
}

// settable reports whether the Go tools can set a variable of type t that its
// declaration leaves alone. The linker sets only strings, and the embed
// directive also slices of bytes and file systems, which have no model.
func settable(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsString != 0
	case *types.Slice:
		b, ok := u.Elem().Underlying().(*types.Basic)
		return ok && b.Kind() == types.Uint8
	}
	return false
}

// packageVariables looks at every function of a package. Any use of a variable
// other than one that only reads it could lead to a write.
func packageVariables(pkg *ssa.Package) map[*ssa.Global]*packageVariable {
	buildPackage(pkg)
	all := map[*ssa.Global]*packageVariable{}
	for _, m := range pkg.Members {
		if v, ok := m.(*ssa.Global); ok {
			all[v] = &packageVariable{}
		}
	}
	start := pkg.Func("init")
	late := map[*ssa.Global]ssa.Value{}
	for _, f := range packageFunctions(pkg) {
		if f.Pkg != nil && f.Pkg != pkg {
			continue // A method of a type that pkg gives another name.
		}
		if decl, ok := f.Syntax().(*ast.FuncDecl); ok && decl.Body != nil && len(f.Blocks) == 0 {
			return nil // The SSA builder failed, so a write could go unseen.
		}
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				if store, ok := inst.(*ssa.Store); ok && f == start {
					if v, ok := store.Addr.(*ssa.Global); ok && all[v] != nil && all[v].stored == nil {
						all[v].stored = store.Val
						if _, ok := store.Val.(*ssa.Global); !ok {
							continue
						}
					}
				}
				if v := lateStore(inst); v != nil && all[v] != nil && late[v] == nil {
					late[v] = inst.(*ssa.Store).Val
					continue
				}
				for _, op := range inst.Operands(nil) {
					v, ok := (*op).(*ssa.Global)
					if !ok || all[v] == nil || all[v].problem != "" && !all[v].shared || readsVariable(inst, v) {
						continue
					}
					load, ok := inst.(*ssa.UnOp)
					shared := ok && load.Op == token.MUL
					if all[v].problem == "" || !shared {
						all[v].problem = changer(f, start) + " can change it"
					}
					all[v].shared = shared
				}
			}
		}
	}
	for v, x := range late {
		all[v].stored, all[v].late = x, true
	}
	return all
}

// changer names a function for a message.
func changer(f, start *ssa.Function) string {
	for f.Parent() != nil {
		f = f.Parent()
		if f == start {
			return "a function literal"
		}
	}
	switch {
	case f == start:
		return "another declaration"
	case strings.HasPrefix(f.Name(), "init#"):
		return "an init function"
	case f.Signature.Recv() != nil:
		return "the method " + f.Name()
	}
	return f.Name()
}

// readsVariable reports whether inst, which uses the address of v, only reads it.
func readsVariable(inst ssa.Instruction, v *ssa.Global) bool {
	switch x := inst.(type) {
	case *ssa.DebugRef:
		return true
	case *ssa.UnOp:
		return x.Op == token.MUL && onlyReads(x)
	case *ssa.IndexAddr:
		return x.X == v && onlyReadsAt(x)
	case *ssa.FieldAddr:
		return x.X == v && onlyReadsAt(x)
	}
	return false
}

// shares reports whether a copy of a value of type t still leads to memory that
// a variable holds. Pointers and interfaces do not count, because what they
// lead to has no model.
func shares(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic, *types.Pointer, *types.Chan, *types.Signature:
		return false
	case *types.Interface:
		_, parameter := types.Unalias(t).(*types.TypeParam)
		return parameter
	case *types.Array:
		return shares(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if shares(f.Type()) {
				return true
			}
		}
		return false
	case *types.Tuple:
		for v := range u.Variables() {
			if shares(v.Type()) {
				return true
			}
		}
		return false
	}
	return true
}

// choice is a value, or the address of one, that comes from fixed variables. It
// is one of the cases, picked by a key that the function computes, or it is
// other. Without a key it is always other.
type choice struct {
	key   ssa.Value
	keys  []constant.Value
	cases []*data
	other *data
	index bool // the key is a position, not the key of a map

	length int64 // the number of elements, if index is set
}

func (c *choice) each(part func(*data) *data) *choice {
	out := &choice{key: c.key, keys: c.keys, other: part(c.other), index: c.index, length: c.length}
	if len(c.cases) != 0 {
		out.cases = make([]*data, 0, len(c.cases))
	}
	for _, d := range c.cases {
		out.cases = append(out.cases, part(d))
	}
	return out
}

// maxChoice bounds the number of comparisons that one read becomes. A slice can
// have maxElements, since a longer one becomes a list in the model.
const (
	maxChoice   = 128
	maxElements = 1024
)

// choice follows v to the package variables that it reads. It returns nil for a
// value from elsewhere, and for one that depends on two computed keys. Since it
// needs no state, a loop does not have to carry such a value.
func (g *graph) choice(v ssa.Value) *choice {
	switch x := v.(type) {
	case *ssa.Global:
		if d, _ := g.variable(x); d != nil {
			return &choice{other: d}
		}
	case *ssa.Parameter:
		if s := g.statics[x]; s != nil {
			return &choice{other: s.value}
		}
		if r := g.refs[x]; r != nil {
			return r.choice(x)
		}
	case *ssa.Alloc:
		if d := g.computedLocal(x); d != nil {
			return &choice{other: d}
		}
	case *ssa.Slice:
		return g.sliceChoice(x)
	case *ssa.UnOp:
		if x.Op == token.MUL {
			if c := g.choice(x.X); c == nil || !types.Identical(c.other.typ, x.X.Type()) {
				return c
			} else {
				return c.each((*data).target)
			}
		}
	case *ssa.ChangeType:
		if c := g.choice(x.X); c != nil {
			return c.each(func(d *data) *data {
				out := *d
				out.typ = x.Type()
				return &out
			})
		}
	case *ssa.FieldAddr:
		return g.fieldChoice(x.X, x.Field)
	case *ssa.Field:
		return g.fieldChoice(x.X, x.Field)
	case *ssa.IndexAddr:
		return g.elementChoice(x.X, x.Index)
	case *ssa.Index:
		return g.elementChoice(x.X, x.Index)
	case *ssa.Lookup:
		if !x.CommaOk {
			value, _ := g.lookupChoice(x)
			return value
		}
	case *ssa.Extract:
		if d := g.computedResult(x); d != nil {
			return &choice{other: d}
		}
		if look, ok := x.Tuple.(*ssa.Lookup); ok {
			value, found := g.lookupChoice(look)
			if x.Index == 1 {
				return found
			}
			return value
		}
	case *ssa.BinOp:
		// Only nil can be compared with a slice or a map.
		if x.Op != token.EQL && x.Op != token.NEQ || !shares(x.X.Type()) {
			return nil
		}
		value := x.X
		if nilConstant(value) {
			value = x.Y
		}
		switch value.Type().Underlying().(type) {
		case *types.Slice, *types.Map:
			if c := g.choice(value); c != nil {
				return c.each(func(d *data) *data {
					if d.opaque {
						return opaqueData(x.Type())
					}
					return constantData(constant.MakeBool(d.set == (x.Op == token.NEQ)), x.Type())
				})
			}
		}
	case *ssa.Call:
		if r := g.refs[x]; r != nil {
			return r.choice(x)
		}
		if b, ok := x.Call.Value.(*ssa.Builtin); ok && b.Name() == "len" {
			if c := g.choice(x.Call.Args[0]); c != nil && shares(x.Call.Args[0].Type()) {
				return c.each(func(d *data) *data {
					if d.opaque {
						return opaqueData(x.Type())
					}
					return constantData(constant.MakeInt64(d.length), x.Type())
				})
			}
		}
	}
	return nil
}

func (g *graph) fieldChoice(from ssa.Value, field int) *choice {
	c := g.choice(from)
	if c == nil {
		return nil
	}
	if _, ok := c.other.typ.Underlying().(*types.Pointer); ok {
		c = c.each((*data).target)
	}
	if _, ok := c.other.typ.Underlying().(*types.Struct); !ok {
		return nil
	}
	return c.each(func(d *data) *data { return d.part(field) })
}

func (g *graph) elementChoice(from, index ssa.Value) *choice {
	c := g.choice(from)
	if c == nil {
		return nil
	}
	if p, ok := c.other.typ.Underlying().(*types.Pointer); ok && smallArray(p.Elem()) {
		c = c.each((*data).target)
	}
	switch c.other.typ.Underlying().(type) {
	case *types.Array, *types.Slice:
	default:
		return nil
	}
	if c.key != nil {
		// An array has the same length in every case, unlike a slice.
		if a, ok := c.other.typ.Underlying().(*types.Array); ok {
			if n := g.staticConstant(index); n != nil && n.Kind() == constant.Int {
				if i, ok := constant.Int64Val(n); ok && i >= 0 && i < a.Len() {
					return c.each(func(d *data) *data { return d.part(int(i)) })
				}
			}
		}
		return nil
	}
	if c.other.opaque {
		return nil
	}
	if i, ok := constantIndex(index); ok && i < c.other.length {
		return &choice{other: c.other.part(int(i))}
	}
	if n := g.staticConstant(index); n != nil && n.Kind() == constant.Int {
		if i, ok := constant.Int64Val(n); ok && i >= 0 && i < c.other.length {
			return &choice{other: c.other.part(int(i))}
		}
	}
	if c.other.length > maxElements {
		return nil
	}
	return elements(c.other, index)
}

// lookupChoice returns the value that a map lookup finds and whether it does.
func (g *graph) lookupChoice(x *ssa.Lookup) (value, found *choice) {
	c := g.choice(x.X)
	if c == nil || c.key != nil {
		return nil, nil
	}
	return lookupIn(c.other, x.Index)
}

// literal is the constant expression for a part of a variable, or nil if the
// model has none.
func (l *lowering) literal(d *data) *Expr {
	typ := l.typ(d.typ)
	switch {
	case d.opaque || typ == "":
		return nil
	case typ == errorRecord:
		return l.declaredError(d)
	case typ == errorFlag:
		return &Expr{Op: "const", Type: typ, Value: strconv.FormatBool(d.err)}
	case d.value != nil:
		return constantOf(d.value, typ)
	case !d.set:
		return l.zeroField(typ, map[string]*Expr{})
	}
	r, ok := l.p.Records[typ]
	if !ok || len(r.Skipped) != 0 || r.Variant {
		return nil // An array or slice with elements has no constant expression.
	}
	e := &Expr{Op: "struct", Type: typ}
	for i := range r.Fields {
		field := l.literal(d.part(i))
		if field == nil {
			return nil
		}
		e.Args = append(e.Args, field)
	}
	return e
}

// choose lowers c, whose key is computed. The caller has checked the bounds.
func (l *lowering) choose(env bindings, c *choice) *Expr {
	typ := l.typ(c.other.typ)
	if c.key == nil {
		return l.literal(c.other)
	}
	if _, ok := c.other.typ.Underlying().(*types.Slice); ok {
		return l.pickSlice(env, c)
	}
	if r, ok := l.p.Records[typ]; ok {
		if len(r.Skipped) != 0 || r.Pointer || r.Variant {
			return nil // What a pointer in a declaration leads to is unknown.
		}
		e := &Expr{Op: "struct", Type: typ}
		for i := range r.Fields {
			field := l.choose(env, c.each(func(d *data) *data { return d.part(i) }))
			if field == nil {
				return nil
			}
			e.Args = append(e.Args, field)
		}
		return e
	}
	key := l.value(env, c.key)
	if l.refs[c.key] != nil {
		key = env[c.key]
	}
	if key == nil {
		return nil
	}
	if c.index && key.Type != "int" {
		key = &Expr{Op: "convert", Type: "int", Args: []*Expr{key}}
	}
	e := &Expr{Op: "lookup", Type: typ, Args: []*Expr{key}}
	other, same := l.literal(c.other), true
	typeOfKeys := l.typ(c.key.Type())
	for i, d := range c.cases {
		k, x := constantOf(c.keys[i], typeOfKeys), l.literal(d)
		if k == nil || x == nil || other == nil || x.Op != "const" || other.Op != "const" {
			return nil
		}
		k.Type = key.Type
		same = same && x.Value == other.Value
		e.Args = append(e.Args, k, x)
	}
	if same {
		return other
	}
	e.Args = append(e.Args, other)
	return e
}

// constantOf writes a constant of type t, or gives nil if Vergo has no such value.
func constantOf(c constant.Value, t string) *Expr {
	switch {
	case c.Kind() == constant.String:
		return &Expr{Op: "const", Type: "string", Value: hex.EncodeToString([]byte(constant.StringVal(c)))}
	case float(t):
		return floatConstant(t, c)
	case c.Kind() == constant.Int || c.Kind() == constant.Bool:
		return &Expr{Op: "const", Type: t, Value: c.ExactString()}
	}
	return nil
}

// fixedValue is the constant that v always has, if it only reads package
// variables.
func (l *lowering) fixedValue(v ssa.Value) *Expr {
	switch v.(type) {
	case nil, *ssa.Global, *ssa.FieldAddr, *ssa.IndexAddr:
		return nil // An address is not a value.
	}
	if c := l.choice(v); c != nil && c.key == nil {
		return l.literal(c.other)
	}
	return nil
}

// PackageVariables lists the package variables that p and its callees read as
// constants.
func (p *Program) PackageVariables() []string {
	out := slices.Clone(p.Variables)
	for _, q := range p.Callees {
		out = append(out, q.PackageVariables()...)
	}
	slices.Sort(out)
	return slices.Compact(out)
}

// maxFixedPasses is the most passes of a loop that a proof follows one by one.
const maxFixedPasses = 32

// FixedPasses guesses how many passes a loop over a package variable or a list
// of arguments takes, with the one that ends it. It returns 0 if p has neither,
// or a large one.
func (p *Program) FixedPasses() int {
	n := 0
	visitExpressions(p, func(e *Expr) bool {
		// A loop reads a list by number. Text only finds one entry of a map.
		if e.Op == "lookup" && e.Args[0].Type != "string" {
			n = max(n, len(e.Args)/2+1)
		}
		if e.Op == "list" {
			n = max(n, len(e.Args)+1)
		}
		return false
	})
	for _, q := range p.Callees {
		n = max(n, q.FixedPasses())
	}
	if n > maxFixedPasses {
		return 0
	}
	return n
}

// ReadsTable reports whether p looks up a slice in a package variable.
func (p *Program) ReadsTable() bool {
	found := false
	visitExpressions(p, func(e *Expr) bool {
		if e.Op == "map-get" && isSequence(e.Type) {
			m := e.Args[0]
			for m.Op == "map-entry" && m.Args[0].Op == "const" {
				m = m.Args[2]
			}
			found = found || m != e.Args[0] && m.Op == "const"
		}
		return false
	})
	return found || slices.ContainsFunc(p.Callees, (*Program).ReadsTable)
}

// fixed reports whether every visit of a loop reads the same v from package
// variables.
func (l *lowering) fixed(v ssa.Value) bool {
	c := l.choice(v)
	return c != nil && c.key == nil
}

// variableRead lowers an instruction that reads a fixed package variable. The
// check, if any, is the bounds check of an index.
func (l *lowering) variableRead(env bindings, inst ssa.Instruction) (handled bool, check *Expr, err error) {
	v, ok := inst.(ssa.Value)
	if !ok || l.refs[v] != nil {
		return false, nil, nil // A call that returns a pointer comes first.
	}
	if handled, check := l.tableRead(env, inst); handled {
		return true, check, nil
	}
	c := l.choice(v)
	if look, ok := inst.(*ssa.Lookup); ok && look.CommaOk {
		// The parts of the result are lowered where they are extracted.
		c, _ = l.lookupChoice(look)
		if c == nil {
			return l.tableLookup(env, look), nil, nil
		}
		return l.value(env, look.Index) != nil, nil, nil
	}
	if look, ok := inst.(*ssa.Lookup); ok && c == nil && l.tableLookup(env, look) {
		return true, nil, nil
	}
	if c == nil {
		if read, ok := inst.(*ssa.UnOp); ok && (l.zoneRead(read) != nil || l.locationValue(read) != nil) {
			return false, nil, nil // A sentinel of net/netip has a model of its own.
		}
		return false, nil, l.variableProblem(inst)
	}
	var index ssa.Value
	switch x := inst.(type) {
	case *ssa.IndexAddr:
		index = x.Index
	case *ssa.Index:
		index = x.Index
	}
	if index != nil && c.index && c.key == index {
		at := l.value(env, index)
		if at == nil {
			return false, nil, nil
		}
		check = l.boundsCheck(int(c.length), at)
	}
	for _, op := range inst.Operands(nil) {
		if g, ok := (*op).(*ssa.Global); ok {
			l.readsConstants(g)
		}
	}
	if at := l.refCheck(env, inst); at != nil {
		check = at
	}
	switch v.(type) {
	case *ssa.IndexAddr, *ssa.FieldAddr:
		return true, check, nil
	}
	_, slice := v.Type().Underlying().(*types.Slice)
	if slice && c.key != nil && l.typ(v.Type()) == "" {
		if e := l.pickSlice(env, c); e != nil {
			env[v] = e
		}
		return true, check, nil
	}
	if e := l.lentElements(v, c); e != nil {
		env[v] = e
		return true, check, nil
	}
	if e := l.passedTable(v, c); e != nil {
		env[v] = e
		return true, check, nil
	}
	if len(*v.Referrers()) == 0 || l.typ(v.Type()) == "" {
		return true, check, nil // Instructions that use a map or a slice look at it themselves.
	}
	e := l.choose(env, c)
	if e == nil && isCollection(l.typ(v.Type())) {
		return true, check, nil
	}
	if e == nil && l.pointers && structPointer(v.Type()) != nil {
		return true, check, nil // Without pointer values, such a pointer has no type here.
	}
	if e == nil {
		if d := c.other; c.key == nil && d.origin != nil && l.answers() {
			if problem := l.alike(d.origin); problem != "" {
				return true, nil, l.variableError(inst, problem)
			}
		}
		return true, nil, l.variableError(inst, "a package variable holds a value here that Vergo cannot read from its declaration")
	}
	env[v] = e
	return true, check, nil
}

// readsConstants records the assumption that nothing else changes v.
func (l *lowering) readsConstants(v *ssa.Global) {
	if isError(derefType(v.Type())) {
		l.p.Erased |= erasedVariable
		if d, _ := l.variable(v); d != nil && d.origin != nil {
			for _, from := range d.origin.through {
				l.readsConstants(from)
			}
		}
	} else {
		l.p.Erased |= erasedTable
	}
	name := v.Pkg.Pkg.Path() + "." + v.Name()
	if i, found := slices.BinarySearch(l.p.Variables, name); !found {
		l.p.Variables = slices.Insert(l.p.Variables, i, name)
	}
}

// variableProblem explains why inst cannot read a package variable.
func (l *lowering) variableProblem(inst ssa.Instruction) error {
	var from ssa.Value
	switch x := inst.(type) {
	case *ssa.UnOp:
		from = x.X
	case *ssa.IndexAddr:
		from = x.X
	case *ssa.FieldAddr:
		from = x.X
	}
	g, ok := from.(*ssa.Global)
	if !ok {
		return nil
	}
	_, problem := l.variable(g)
	if problem == "" {
		return nil
	}
	return l.variableError(inst, fmt.Sprintf("package variable %s is not a known constant: %s", g.Name(), problem))
}

func (l *lowering) variableError(inst ssa.Instruction, message string) error {
	// The refusal concerns global state, regardless of the operand type.
	err := l.instructionFailure(inst, message)
	err.message, err.feature = message, FeatureGlobal
	return err
}
