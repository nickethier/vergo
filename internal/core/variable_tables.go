package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A package table can hold slices or more tables, as in
//
//	var grants = map[Role][]string{Admin: {"read", "write"}, Viewer: {"read"}}
//	var next = map[State]map[State]bool{New: {Paid: true}}
//
// What a computed key finds there is not one constant after a comparison, as for
// the lookup operation. The model is a map with the entries of the declaration
// instead, like one that a function builds, and a map-get with the key. The
// entries of an inner table are the results of a lookup with the second key.

// maxTableCells bounds how many elements the slices of one table can have, since
// the model of each read contains them all.
const maxTableCells = 1024

// pick returns a map-get with the key of c, in a map with an entry for each case.
// The elements have type typ, and each gives their models. The value for any
// other key of a map is zero, as for map-get.
func (l *lowering) pick(env bindings, c *choice, typ string, each func(*data) *Expr) *Expr {
	key := l.value(env, c.key)
	if key == nil {
		return nil
	}
	if c.index && key.Type != "int" {
		key = &Expr{Op: "convert", Type: "int", Args: []*Expr{key}}
	}
	keys, cases := slices.Clone(c.keys), slices.Clone(c.cases)
	if c.index {
		// The bounds check leaves this position for the last element.
		keys, cases = append(keys, constant.MakeInt64(int64(len(keys)))), append(cases, c.other)
	}
	var entries []tableEntry
	for i, d := range cases {
		var at types.Type = types.Typ[types.Int]
		if !c.index {
			at = c.key.Type()
		}
		entries = append(entries, tableEntry{l.value(nil, ssa.NewConst(keys[i], at)), each(d)})
	}
	return l.tableGet(key, typ, entries)
}

type tableEntry struct{ key, value *Expr }

// tableGet looks key up among entries whose keys are different constants.
func (l *lowering) tableGet(key *Expr, typ string, entries []tableEntry) *Expr {
	if key == nil || !mapKey(key.Type) || !l.p.mapElement(typ) {
		return nil
	}
	t := "map[" + key.Type + "]" + typ
	e := &Expr{Op: "const", Type: t, Value: "[]"}
	for _, x := range slices.Backward(entries) {
		if x.key == nil || x.value == nil {
			return nil
		}
		k := *x.key
		k.Type = key.Type
		e = &Expr{Op: "map-entry", Type: t, Args: []*Expr{&k, x.value, e}}
	}
	return &Expr{Op: "map-get", Type: typ, Args: []*Expr{e, key}}
}

// pickSlice lowers a slice that a computed key finds in a package variable.
func (l *lowering) pickSlice(env bindings, c *choice) *Expr {
	t := l.argument(c.other.typ)
	if !isSequence(t) {
		return nil
	}
	cells := int64(0)
	set := false
	for _, d := range append(slices.Clone(c.cases), c.other) {
		if d.opaque {
			return nil
		}
		set = set || d.set
		if cells += d.length; cells > maxTableCells {
			return nil
		}
	}
	if !set {
		return zeroLiteral(t)
	}
	if !l.work.charge(int(cells), maxIRSize) {
		return nil
	}
	return l.pick(env, c, t, l.tableValue)
}

// tableValue is like literal, but also has a model for a slice with elements.
func (l *lowering) tableValue(d *data) *Expr {
	if d.opaque {
		return nil
	}
	if _, ok := d.typ.Underlying().(*types.Slice); !ok {
		if e := l.literal(d); e != nil {
			return e
		}
		typ := l.typ(d.typ)
		r, ok := l.p.Records[typ]
		if !ok || len(r.Skipped) != 0 || r.Pointer || r.Variant {
			return nil
		}
		e := &Expr{Op: "struct", Type: typ}
		for i := range r.Fields {
			field := l.tableValue(d.part(i))
			if field == nil {
				return nil
			}
			e.Args = append(e.Args, field)
		}
		return e
	}
	t := l.argument(d.typ)
	if !isSequence(t) || d.length > maxTableCells {
		return nil
	}
	if d.length == 0 {
		return zeroLiteral(t)
	}
	e := &Expr{Op: "list", Type: t}
	for i := range int(d.length) {
		x := l.tableValue(d.part(i))
		if x == nil {
			return nil
		}
		e.Args = append(e.Args, x)
	}
	return e
}

// tableLookup lowers a lookup in an inner table, as in next[from][to], or in one
// whose keys are structs.
func (l *lowering) tableLookup(env bindings, x *ssa.Lookup) bool {
	t, ok := x.X.Type().Underlying().(*types.Map)
	if !ok {
		return false
	}
	c := l.choice(x.X)
	if c == nil {
		return false
	}
	typ := l.argument(t.Elem())
	if c.key == nil {
		return len(c.other.tuples) != 0 && bindLookup(env, x, l.tupleLookup(env, c.other, x.Index, typ, false), l.tupleLookup(env, c.other, x.Index, "bool", true))
	}
	inner := func(found bool) func(*data) *Expr {
		return func(d *data) *Expr {
			value, has := lookupIn(d, x.Index)
			if value == nil {
				return nil
			}
			if found {
				value = has
			}
			if value.key == nil {
				return l.tableValue(value.other)
			}
			return l.choose(env, value)
		}
	}
	return bindLookup(env, x, l.pick(env, c, typ, inner(false)), l.pick(env, c, "bool", inner(true)))
}

// bindLookup binds the results of x, unless they have no model.
func bindLookup(env bindings, x *ssa.Lookup, value, has *Expr) bool {
	if value == nil || has == nil {
		return false
	}
	if !x.CommaOk {
		env[x] = value
		return true
	}
	for _, use := range *x.Referrers() {
		if part, ok := use.(*ssa.Extract); ok {
			if env[part] = value; part.Index == 1 {
				env[part] = has
			}
		}
	}
	return true
}

// tupleLookup looks for a struct in the keys of d, one field after the other: the
// entries with the same first field are a table for the second one, and so on.
// It returns the element, or whether there is one.
func (l *lowering) tupleLookup(env bindings, d *data, index ssa.Value, typ string, found bool) *Expr {
	at := l.value(env, index)
	if at == nil || len(d.tuples) > maxChoice {
		return nil
	}
	r, ok := l.p.Records[at.Type]
	if !ok || len(r.Skipped) != 0 || r.Pointer || r.Variant {
		return nil
	}
	var in func(field int, entries []int) *Expr
	in = func(field int, entries []int) *Expr {
		if field == len(r.Fields) {
			if found {
				return boolLiteral(true)
			}
			return l.tableValue(d.parts[entries[0]])
		}
		var table []tableEntry
		for len(entries) != 0 {
			key := d.tuples[entries[0]].part(field)
			var with, without []int
			for _, i := range entries {
				if d.tuples[i].part(field).key() == key.key() {
					with = append(with, i)
				} else {
					without = append(without, i)
				}
			}
			rest := in(field+1, with)
			table = append(table, tableEntry{l.literal(key), rest})
			entries = without
		}
		part := l.field(at, field)
		return l.tableGet(part, typ, table)
	}
	all := make([]int, len(d.tuples))
	for i := range all {
		all[i] = i
	}
	return in(0, all)
}

// passedTable returns the entries of a fixed map that goes to a function. Other
// uses of the map look at the declaration themselves.
func (l *lowering) passedTable(v ssa.Value, c *choice) *Expr {
	if _, ok := v.Type().Underlying().(*types.Map); !ok || c.key != nil || c.other.opaque || len(c.other.tuples) != 0 || len(c.other.keys) > maxChoice {
		return nil
	}
	if !slices.ContainsFunc(*v.Referrers(), func(use ssa.Instruction) bool {
		call, ok := use.(*ssa.Call)
		if !ok {
			return false
		}
		_, builtin := call.Call.Value.(*ssa.Builtin)
		return !builtin
	}) {
		return nil
	}
	t := l.argument(v.Type())
	if !isMap(t) {
		return nil
	}
	e := zeroLiteral(t)
	for i, k := range slices.Backward(c.other.keys) {
		key, value := l.value(nil, k), l.tableValue(c.other.parts[i])
		if key == nil || value == nil {
			return nil
		}
		e = &Expr{Op: "map-entry", Type: t, Args: []*Expr{key, value, e}}
	}
	return e
}

// lookupIn returns what x finds in the map d and whether it finds anything.
func lookupIn(d *data, x ssa.Value) (value, found *choice) {
	t, ok := d.typ.Underlying().(*types.Map)
	if !ok || d.opaque || len(d.tuples) != 0 || len(d.keys) > maxChoice {
		return nil, nil
	}
	truth := func(b bool) *data { return constantData(constant.MakeBool(b), types.Typ[types.Bool]) }
	value, found = &choice{key: x, other: zeroData(t.Elem())}, &choice{key: x, other: truth(false)}
	for i, key := range d.keys {
		value.keys, value.cases = append(value.keys, key.Value), append(value.cases, d.parts[i])
		found.keys, found.cases = append(found.keys, key.Value), append(found.cases, truth(true))
	}
	if key, ok := x.(*ssa.Const); ok && key.Value != nil {
		for i, k := range value.keys {
			if constant.Compare(k, token.EQL, key.Value) {
				return &choice{other: value.cases[i]}, &choice{other: truth(true)}
			}
		}
		return &choice{other: value.other}, &choice{other: truth(false)}
	}
	return value, found
}
