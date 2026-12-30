package core

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A map can lead from names to functions, as in
//
//	var ops = map[string]func(int, int) int{"add": add, "sub": sub}
//
// The copy knows the entries. What a key finds there depends on the run, so
// ops[name] becomes a function of its own. It compares the key with that of each
// entry and calls the function of the entry:
//
//	func(a, b int) int {
//		if key == "sub" { return sub(a, b) }
//		if key == "add" { return add(a, b) }
//		panic("call of a nil function")
//	}
//
// The newest entry comes first, because it replaces older ones with its key. A
// map of structs with functions gives such a function for each field.
//
// The map can also be a local variable or a field that methods write to, see
// function_objects.go. Then no other name of the map may be in use.

// mapEntryKey is the key of an entry: a constant, or a value that the copy keeps.
type mapEntryKey struct {
	value constant.Value
	kept  *capture
}

func (k mapEntryKey) text() string {
	if k.value != nil {
		return k.value.ExactString()
	}
	return "?"
}

// maxTableEntries bounds the functions in one table.
const maxTableEntries = 64

// functionChoice is what a key finds in a map. It is the body of a function.
type functionChoice struct {
	known   *functionVar // the map when the key was looked up
	key     mapEntryKey
	keyType types.Type
	field   string // The function returns this field of the struct that it finds.

	body         *ast.EmptyStmt // stands for the body
	keyVar, from types.Object
	call         *ast.CallExpr
	callee       types.Object
	result       types.Type
}

// isFunctionMap is true for a type such as map[string]func(int) int, or for a
// map of structs with functions.
func isFunctionMap(t types.Type) bool {
	if t == nil {
		return false
	}
	if _, param := types.Unalias(t).(*types.TypeParam); param {
		return false
	}
	m, ok := t.Underlying().(*types.Map)
	if !ok || !isFunctionType(m.Elem()) && !isFunctionStruct(m.Elem()) {
		return false
	}
	key, ok := m.Key().Underlying().(*types.Basic)
	return ok && key.Info()&(types.IsInteger|types.IsString|types.IsBoolean) != 0
}

// holds returns the functions that the copy knows for a variable or a field, or
// nil.
func (u *copyUnit) holds(e ast.Expr) *functionVar {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		return u.knownVariable(u.src.info.Uses[x])
	case *ast.SelectorExpr:
		if u.src.info.Selections[x] == nil {
			return u.knownVariable(u.src.info.Uses[x.Sel])
		}
		return u.functionField(x)
	}
	return nil
}

func (u *copyUnit) knownVariable(o types.Object) *functionVar {
	if o == nil {
		return nil
	}
	if known := u.known[o]; known != nil {
		return known
	}
	if v, ok := o.(*types.Var); ok {
		return u.c.packageTable(u, v)
	}
	return nil
}

// mapVariable returns the entries of a map with functions, or nil.
func (u *copyUnit) mapVariable(e ast.Expr) *functionVar {
	if known := u.holds(e); known != nil && known.mapped {
		return known
	}
	return nil
}

// functionMap returns the entries of a new map, or of a variable that then has
// another name.
func (u *copyUnit) functionMap(e ast.Expr) *functionVar {
	info := u.src.info
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident, *ast.SelectorExpr:
		if id, ok := x.(*ast.Ident); ok {
			if _, null := info.Uses[id].(*types.Nil); null {
				return &functionVar{list: true, mapped: true, null: true, room: &spareRoom{}}
			}
		}
		known := u.mapVariable(e)
		if known != nil {
			if known.room.used = true; known.null {
				return nil // A write to one name would not show in the other.
			}
		}
		return known
	case *ast.CallExpr:
		if info.Types[x.Fun].IsType() {
			return u.functionMap(x.Args[0])
		}
		if builtinName(info, x) == "make" && isFunctionMap(info.TypeOf(x)) {
			if len(x.Args) > 1 && info.Types[x.Args[1]].Value == nil {
				return nil
			}
			return &functionVar{list: true, mapped: true, room: &spareRoom{}}
		}
	case *ast.CompositeLit:
		if !isFunctionMap(info.TypeOf(x)) {
			return nil
		}
		out := &functionVar{list: true, mapped: true, room: &spareRoom{}}
		for _, el := range x.Elts {
			pair := el.(*ast.KeyValueExpr)
			key := info.Types[pair.Key].Value
			if key == nil {
				u.fail(pair.Pos(), "a map of functions with a key that is not a constant")
			}
			out.keys = append(out.keys, mapEntryKey{value: key})
			out.elements = append(out.elements, u.element(pair.Value))
		}
		return out
	}
	return nil
}

// element returns a function, or a struct with functions, that goes into a map.
func (u *copyUnit) element(e ast.Expr) *functionValue {
	v := u.value(e, true)
	if v == nil {
		u.fail(e.Pos(), "Vergo cannot tell which function this is")
	}
	return v
}

// stored returns the map from with the entries of more.
func (u *copyUnit) stored(from, more *functionVar, pos token.Pos) *functionVar {
	if from.room.used {
		u.fail(pos, "a write to a map of functions that may have a second name")
	}
	if from.null {
		u.fail(pos, "a write to a nil map of functions")
	}
	out := &functionVar{list: true, mapped: true, room: from.room, elements: slices.Concat(from.elements, more.elements), keys: slices.Concat(from.keys, more.keys)}
	if len(out.elements) > maxTableEntries {
		u.fail(pos, "a map with too many functions")
	}
	if from.guarded() || more.guarded() {
		for i := range from.elements {
			out.when = append(out.when, from.guard(i))
		}
		for i := range more.elements {
			out.when = append(out.when, more.guard(i))
		}
	}
	return out
}

// mapKeyOf evaluates a key for later use. It moves it before the statement if it
// has to be used more than once.
func (u *copyUnit) mapKeyOf(e ast.Expr, t types.Type, once bool) mapEntryKey {
	if v := u.constantValue(e); v != nil {
		return mapEntryKey{value: v}
	}
	c := u.argument(e, u.typ(t, e.Pos()))
	if again := u.repeatable(c.expr()); !c.stable && again != nil {
		c = *again
	}
	if c.stable || once {
		return mapEntryKey{kept: &c}
	}
	if !u.canHoist(e) {
		u.fail(e.Pos(), "a key of a map of functions that Vergo cannot evaluate first")
	}
	return mapEntryKey{kept: u.before(c, e.Pos())}
}

// before evaluates c before the current statement.
func (u *copyUnit) before(c capture, pos token.Pos) *capture {
	v := u.own(types.NewVar(pos, u.pkg.pkg, "key", c.typ))
	u.pending = append(u.pending, u.c.assignment(v, c.expr(), token.DEFINE, pos))
	kept := u.captured(v)
	return &kept
}

// same compares a key with that of an entry. The result can be a constant.
func (u *copyUnit) same(a, b mapEntryKey, t types.Type, pos token.Pos) ast.Expr {
	if a.value != nil && b.value != nil {
		return u.c.truth(constant.Compare(a.value, token.EQL, b.value), pos)
	}
	side := func(k mapEntryKey) ast.Expr {
		if k.value != nil {
			return u.c.constant(k.value, t, pos)
		}
		return k.kept.expr()
	}
	return u.c.binary(side(a), token.EQL, side(b), types.Typ[types.Bool], pos)
}

func (c *copier) truth(v bool, pos token.Pos) ast.Expr {
	return c.constant(constant.MakeBool(v), types.Typ[types.Bool], pos)
}

// both and either join conditions, which can be constants.
func (c *copier) both(a, b ast.Expr, pos token.Pos) ast.Expr   { return c.join(token.LAND, a, b, pos) }
func (c *copier) either(a, b ast.Expr, pos token.Pos) ast.Expr { return c.join(token.LOR, a, b, pos) }

func (c *copier) join(op token.Token, a, b ast.Expr, pos token.Pos) ast.Expr {
	stop := op == token.LOR
	for _, p := range [][2]ast.Expr{{a, b}, {b, a}} {
		if v := c.info.Types[p[0]].Value; v != nil {
			if constant.BoolVal(v) == stop {
				return p[0]
			}
			return p[1]
		}
	}
	return c.binary(a, op, b, types.Typ[types.Bool], pos)
}

func (c *copier) not(a ast.Expr, pos token.Pos) ast.Expr {
	if v := c.info.Types[a].Value; v != nil {
		return c.truth(!constant.BoolVal(v), pos)
	}
	return c.unary(token.NOT, a, types.Typ[types.Bool], pos)
}

// matches is the condition that entry i is in the map and has the key.
func (u *copyUnit) matches(known *functionVar, i int, key mapEntryKey, t types.Type, pos token.Pos) ast.Expr {
	equal := u.same(key, known.keys[i], t, pos)
	if there := u.present(known, i, pos); there != nil {
		return u.c.both(there, equal, pos)
	}
	return equal
}

// found is the condition that the map has the key. If full is set, the function
// there also must not be nil.
func (u *copyUnit) foundKey(known *functionVar, key mapEntryKey, t types.Type, full bool, pos token.Pos) ast.Expr {
	has := u.c.truth(false, pos)
	for i, e := range known.elements {
		here := u.matches(known, i, key, t, pos)
		if !full || e.code != nil && e.code.choice == nil {
			has = u.c.either(has, here, pos)
			continue
		}
		there := u.notNil(e, pos)
		has = u.c.either(u.c.both(here, there, pos), u.c.both(u.c.not(u.matches(known, i, key, t, pos), pos), has, pos), pos)
	}
	return has
}

// notNil is the condition that a function is not nil.
func (u *copyUnit) notNil(v *functionValue, pos token.Pos) ast.Expr {
	if v.code == nil || v.code.choice == nil {
		return u.c.truth(v.code != nil, pos)
	}
	known, key := v.chosenFrom()
	return u.foundKey(known, key, v.code.choice.keyType, true, pos)
}

// chosenFrom returns the map and the key of a choice.
func (v *functionValue) chosenFrom() (*functionVar, mapEntryKey) {
	c, rest := v.code.choice, v.captures
	key := c.key
	if key.kept != nil {
		key.kept, rest = &rest[0], rest[1:]
	}
	i := 0
	return c.known.rebuild(func(capture) capture {
		i++
		return rest[i-1]
	}), key
}

// lookup returns the function that the key finds in a map.
func (u *copyUnit) lookup(known *functionVar, key mapEntryKey, m *types.Map, at ast.Node) *functionValue {
	if m := u.settledEntry(known, key); m >= 0 {
		if m == len(known.elements) {
			return &functionValue{}
		}
		return known.elements[m]
	}
	return u.choiceOf(known, key, m.Key(), m.Elem(), "", at)
}

// settledEntry returns the entry that a constant key finds, or the number of
// entries if it finds none. It returns -1 if that depends on the run.
func (u *copyUnit) settledEntry(known *functionVar, key mapEntryKey) int {
	for i := len(known.elements) - 1; i >= 0; i-- {
		k := known.keys[i]
		if k.value == nil || key.value == nil {
			return -1
		}
		if !constant.Compare(k.value, token.EQL, key.value) {
			continue
		}
		if known.guard(i) != nil {
			return -1
		}
		return i
	}
	return len(known.elements)
}

// choiceOf makes the function described at the top of this file. If field is
// set, the function takes nothing and returns that field, which has type t.
func (u *copyUnit) choiceOf(known *functionVar, key mapEntryKey, keyType, t types.Type, field string, at ast.Node) *functionValue {
	keyType, t = u.typ(keyType, at.Pos()), u.typ(t, at.Pos())
	pos, end := at.Pos(), at.End()
	pkg := u.pkg.pkg
	frozen := *known
	if frozen.room != nil {
		frozen.room = &spareRoom{used: true}
	}
	c := &functionChoice{known: &frozen, key: key, keyType: keyType, field: field, body: &ast.EmptyStmt{Semicolon: pos, Implicit: true}}
	src := &packageSource{info: newInfo(), decls: map[*types.Func]*ast.FuncDecl{}, files: map[*ast.FuncDecl]*ast.File{}, writes: map[ast.Node]*variableUses{}, choice: c}
	var sig *types.Signature
	if field != "" {
		c.result = t
		sig = types.NewSignatureType(nil, nil, nil, nil, types.NewTuple(types.NewVar(pos, pkg, "", t)), false)
	} else {
		sig = t.Underlying().(*types.Signature)
		if slices.ContainsFunc(tupleTypes(sig.Params()), holdsFunctions) || slices.ContainsFunc(tupleTypes(sig.Results()), holdsFunctions) {
			u.fail(pos, "a map of functions that take or return functions")
		}
	}
	params := &ast.FieldList{Opening: pos, Closing: pos}
	call := &ast.CallExpr{Lparen: pos, Rparen: pos}
	var vars []*types.Var
	for i := range sig.Params().Len() {
		p := types.NewParam(pos, pkg, fmt.Sprintf("p%d", i), sig.Params().At(i).Type())
		vars = append(vars, p)
		def, use := &ast.Ident{NamePos: pos, Name: p.Name()}, &ast.Ident{NamePos: pos, Name: p.Name()}
		src.info.Defs[def], src.info.Uses[use] = p, p
		tv := u.c.addressable()
		tv.Type = p.Type()
		src.info.Types[use] = tv
		params.List = append(params.List, &ast.Field{Names: []*ast.Ident{def}, Type: &ast.Ident{NamePos: pos, Name: "_"}})
		call.Args = append(call.Args, use)
	}
	if sig.Variadic() {
		call.Ellipsis = pos
	}
	results := &ast.FieldList{Opening: pos, Closing: pos}
	for range sig.Results().Len() {
		results.List = append(results.List, &ast.Field{Type: &ast.Ident{NamePos: pos, Name: "_"}})
	}
	sig = types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), sig.Results(), sig.Variadic())
	c.callee = types.NewVar(pos, pkg, "chosen", t)
	fun := &ast.Ident{NamePos: pos, Name: "chosen"}
	src.info.Uses[fun] = c.callee
	src.info.Types[fun] = types.TypeAndValue{Type: t}
	call.Fun, c.call = fun, call
	switch sig.Results().Len() {
	case 1:
		src.info.Types[call] = types.TypeAndValue{Type: sig.Results().At(0).Type()}
	default:
		src.info.Types[call] = types.TypeAndValue{Type: types.NewTuple(slices.Collect(sig.Results().Variables())...)}
	}
	c.keyVar, c.from = types.NewVar(pos, pkg, "key", keyType), types.NewVar(pos, pkg, "table", types.NewMap(keyType, t))
	body := &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{c.body}, Rbrace: end}
	lit := &ast.FuncLit{Type: &ast.FuncType{Func: pos, Params: params, Results: results}, Body: body}
	src.info.Types[lit] = types.TypeAndValue{Type: sig}
	decl := &ast.FuncDecl{Name: &ast.Ident{NamePos: pos, Name: "chosen"}, Type: &ast.FuncType{Func: pos, Params: &ast.FieldList{Opening: pos, Closing: pos}},
		Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{&ast.ExprStmt{X: lit}}, Rbrace: end}}
	u.literals++
	code := &functionCode{id: len(u.c.codes) + len(u.c.literals) + 1, src: src, decl: decl, lit: lit, unit: u, sig: sig, name: fmt.Sprintf("%s_func%d", u.name, u.literals), choice: c}
	u.c.literals[literalKey{unit: u, lit: lit}] = code
	v := &functionValue{code: code}
	if key.kept != nil {
		code.free = append(code.free, freeVar{from: c.keyVar})
		v.captures = append(v.captures, *key.kept)
	}
	code.free = append(code.free, freeVar{from: c.from, known: c.known})
	v.captures = append(v.captures, c.known.captures()...)
	return v
}

// chosen copies the body of a choice.
func (u *copyUnit) chosen() []ast.Stmt {
	c, pos := u.src.choice, u.src.choice.body.Pos()
	known, key := u.known[c.from], c.key
	if key.kept != nil {
		k := u.captured(u.vars[c.keyVar])
		key.kept = &k
	}
	var out []ast.Stmt
	for i := len(known.elements) - 1; i >= 0; i-- {
		cond := u.matches(known, i, key, c.keyType, pos)
		if v := u.c.info.Types[cond].Value; v != nil && !constant.BoolVal(v) {
			continue
		}
		var list []ast.Stmt
		u.perhaps(func() { list = u.entry(known.elements[i]) })
		if u.c.info.Types[cond].Value != nil {
			return append(out, list...)
		}
		out = append(out, &ast.IfStmt{If: pos, Cond: cond, Body: &ast.BlockStmt{Lbrace: pos, List: list, Rbrace: pos}})
	}
	return append(out, u.entry(nil)...)
}

// entry is what the choice does with an entry, or without one if e is nil.
func (u *copyUnit) entry(e *functionValue) []ast.Stmt {
	c := u.src.choice
	pos := c.body.Pos()
	if c.field != "" {
		value := u.c.zero(c.result, pos)
		if e != nil {
			_, field := e.field(c.field)
			value = *field
		}
		return u.giveBack([]ast.Expr{value.expr()}, pos)
	}
	sig := u.typ(c.callee.Type(), pos).Underlying().(*types.Signature)
	if e == nil || e.code == nil {
		return []ast.Stmt{u.c.nilPanic(pos)}
	}
	u.known[c.callee] = &functionVar{elements: []*functionValue{e}}
	defer delete(u.known, c.callee)
	if sig.Results().Len() == 0 {
		return append(u.stmt(&ast.ExprStmt{X: c.call}), u.stmt(&ast.ReturnStmt{Return: pos})...)
	}
	return u.stmt(&ast.ReturnStmt{Return: pos, Results: []ast.Expr{c.call}})
}

// giveBack returns values that are already copied.
func (u *copyUnit) giveBack(values []ast.Expr, pos token.Pos) []ast.Stmt {
	if u.inside == nil || u.unfollowed {
		return []ast.Stmt{&ast.ReturnStmt{Return: pos, Results: values}}
	}
	if u.maybe != 0 {
		u.left = true
	}
	var out []ast.Stmt
	for i, e := range values {
		out = append(out, u.c.assignment(u.results[i], e, token.ASSIGN, pos))
	}
	return append(out, &ast.BranchStmt{TokPos: pos, Tok: token.BREAK, Label: u.c.use(u.leave, pos)})
}

// nilPanic is a statement for the call of a nil function. The model records only
// that Go panics.
func (c *copier) nilPanic(pos token.Pos) ast.Stmt {
	text := c.constant(constant.MakeString("call of a nil function"), types.Typ[types.String], pos)
	return &ast.ExprStmt{X: c.builtin(`panic("")`, pos, text)}
}

// lookupStruct returns the struct that the key finds in a map. Each field is a
// function of the key.
func (u *copyUnit) lookupStruct(known *functionVar, key mapEntryKey, m *types.Map, at ast.Node) *functionValue {
	settled := u.settledEntry(known, key)
	if settled >= 0 && settled < len(known.elements) {
		return known.elements[settled]
	}
	pos := at.Pos()
	t := u.typ(m.Elem(), pos)
	v := &functionValue{}
	var fields []recordField
	var free []freeVar
	for f := range t.Underlying().(*types.Struct).Fields() {
		field := recordField{field: f, from: len(v.captures)}
		switch {
		case isFunctionType(f.Type()):
			value := &functionValue{}
			if settled < 0 {
				inside := &functionVar{list: true, mapped: true, null: known.null, when: known.when, keys: known.keys}
				for _, e := range known.elements {
					at, _ := e.field(f.Name())
					inside.elements = append(inside.elements, at.elements[0])
				}
				value = u.choiceOf(inside, key, m.Key(), f.Type(), "", at)
			}
			field.known = &functionVar{elements: []*functionValue{value}}
			v.captures = append(v.captures, value.captures...)
			free = append(free, freeVar{from: f, known: field.known})
		case holdsFunctions(f.Type()):
			u.fail(pos, "a map of structs with lists of functions")
		case settled >= 0:
			zero := u.c.zero(f.Type(), pos)
			field.fixed = &zero
		default:
			pick := u.choiceOf(known, key, m.Key(), f.Type(), f.Name(), at)
			call := &ast.CallExpr{Fun: &ast.Ident{NamePos: pos, Name: "field"}, Lparen: pos, Rparen: pos}
			v.captures = append(v.captures, capture{typ: f.Type(), expr: func() ast.Expr {
				fn, args, _ := u.bindCopy(pick, call)
				out := &ast.CallExpr{Fun: fn, Lparen: pos, Args: args, Rparen: pos}
				u.c.info.Types[out] = types.TypeAndValue{Type: f.Type()}
				return out
			}})
		}
		field.n = len(v.captures) - field.from
		fields = append(fields, field)
	}
	code := &functionCode{id: len(u.c.codes) + len(u.c.literals) + 1, name: "struct", record: fields, free: free}
	u.c.codes[fmt.Sprintf("found|%d", code.id)] = code
	v.code = code
	return v
}

// entryAt returns what x finds in a map with functions, or nil if x is no such
// expression.
func (u *copyUnit) entryAt(x *ast.IndexExpr) *functionValue {
	known := u.mapVariable(x.X)
	if known == nil {
		return nil
	}
	m := u.src.info.TypeOf(x.X).Underlying().(*types.Map)
	structs := isFunctionStruct(m.Elem())
	key := u.mapKeyOf(x.Index, m.Key(), !structs)
	if structs {
		return u.lookupStruct(known, key, m, x)
	}
	return u.lookup(known, key, m, x)
}

// mapStmt copies a statement about a map with functions: a store, or a lookup
// that also says whether the key is there.
func (u *copyUnit) mapStmt(s *ast.AssignStmt) ([]ast.Stmt, bool) {
	info := u.src.info
	if len(s.Rhs) != 1 {
		return nil, false
	}
	if len(s.Lhs) == 1 {
		x, ok := ast.Unparen(s.Lhs[0]).(*ast.IndexExpr)
		if !ok || s.Tok != token.ASSIGN {
			return nil, false
		}
		known := u.mapVariable(x.X)
		if known == nil {
			return nil, false
		}
		return u.storeEntry(known, x, s.Rhs[0]), true
	}
	x, ok := ast.Unparen(s.Rhs[0]).(*ast.IndexExpr)
	if !ok || len(s.Lhs) != 2 {
		return nil, false
	}
	known := u.mapVariable(x.X)
	if known == nil {
		return nil, false
	}
	m := info.TypeOf(x.X).Underlying().(*types.Map)
	key := u.mapKeyOf(x.Index, m.Key(), false)
	out := u.take()
	if id, ok := s.Lhs[0].(*ast.Ident); !ok || id.Name != "_" {
		o, _ := info.Defs[id].(*types.Var)
		if !ok || o == nil || isFunctionStruct(o.Type()) && !u.onlyReads(o) {
			u.fail(s.Pos(), "a function from a map in a variable that Vergo does not follow")
		}
		var v *functionValue
		if isFunctionStruct(o.Type()) {
			v = u.lookupStruct(known, key, m, x)
		} else {
			v = u.lookup(known, key, m, x)
		}
		out = append(out, u.remember(o, &functionVar{elements: []*functionValue{v}}, false, s.Pos())...)
	}
	if id, ok := s.Lhs[1].(*ast.Ident); ok && id.Name == "_" {
		return out, true
	}
	set := &ast.AssignStmt{TokPos: s.TokPos, Tok: s.Tok, Rhs: []ast.Expr{u.foundKey(known, key, u.typ(m.Key(), x.Pos()), false, x.Pos())}}
	if id, ok := s.Lhs[1].(*ast.Ident); s.Tok == token.DEFINE && ok && info.Defs[id] == nil {
		set.Tok = token.ASSIGN
	}
	set.Lhs = []ast.Expr{u.expr(s.Lhs[1])}
	return append(out, set), true
}

// storeEntry copies m[key] = f.
func (u *copyUnit) storeEntry(known *functionVar, x *ast.IndexExpr, value ast.Expr) []ast.Stmt {
	m := u.src.info.TypeOf(x.X).Underlying().(*types.Map)
	c := u.argument(x.Index, u.typ(m.Key(), x.Pos()))
	key := mapEntryKey{kept: &c}
	if v := u.constantValue(x.Index); v != nil {
		key = mapEntryKey{value: v}
	}
	more := &functionVar{list: true, mapped: true, keys: []mapEntryKey{key}, elements: []*functionValue{u.element(value)}}
	place := u.placeOf(x.X)
	if place == nil {
		u.fail(x.Pos(), "a write to a map of functions that is not a local variable")
	}
	next, out := u.extend(known, more, place.site, x)
	place.set(next)
	return append(u.take(), out...)
}

// functionPlace is a variable or a field with functions that the copy can change.
type functionPlace struct {
	site *variableSite
	set  func(*functionVar)
}

func (u *copyUnit) placeOf(e ast.Expr) *functionPlace {
	switch x := ast.Unparen(e).(type) {
	case *ast.Ident:
		o := u.src.info.Uses[x]
		if u.known[o] == nil || u.sites[o] == nil || u.uses.captured[o] || u.uses.shared[o] {
			return nil
		}
		return &functionPlace{u.sites[o], func(v *functionVar) { u.known[o] = v }}
	case *ast.SelectorExpr:
		if o := u.objectAt(x.X); o != nil && o.functions[x.Sel.Name] != nil {
			return &functionPlace{o.site, func(v *functionVar) { o.functions[x.Sel.Name], o.version = v, o.version+1 }}
		}
	}
	return nil
}

// nilTest copies a comparison of a function, a list or a map with nil whose
// result depends on the run. It returns nil for any other expression.
func (u *copyUnit) nilTest(x *ast.BinaryExpr) ast.Expr {
	if x.Op != token.EQL && x.Op != token.NEQ {
		return nil
	}
	e := x.X
	if u.src.info.Types[x.X].IsNil() {
		e = x.Y
	} else if !u.src.info.Types[x.Y].IsNil() {
		return nil
	}
	pos := x.Pos()
	var there ast.Expr
	if i, ok := ast.Unparen(e).(*ast.IndexExpr); ok && u.mapVariable(i.X) != nil && isFunctionType(u.src.info.TypeOf(e)) {
		known := u.mapVariable(i.X)
		m := u.src.info.TypeOf(i.X).Underlying().(*types.Map)
		there = u.foundKey(known, u.mapKeyOf(i.Index, m.Key(), false), u.typ(m.Key(), pos), true, pos)
	} else if known := u.holds(e); known == nil {
		return nil
	} else if known.list {
		if _, ok := known.isNil(); ok || known.mapped {
			return nil
		}
		there = u.c.binary(u.size(known, pos), token.NEQ, u.c.number(0, pos), types.Typ[types.Bool], pos)
	} else {
		there = u.notNil(known.elements[0], pos)
	}
	if x.Op == token.EQL {
		return u.c.not(there, pos)
	}
	return there
}

// packageTable returns the functions in a package variable that nothing changes.
// It returns nil for any other variable.
func (c *copier) packageTable(u *copyUnit, o *types.Var) *functionVar {
	if o.IsField() || o.Pkg() == nil || o.Parent() != o.Pkg().Scope() || !holdsTable(o.Type()) || !sameModule(u.pkg.pkg, o.Pkg()) {
		return nil
	}
	if known, ok := c.tables[o]; ok {
		return known
	}
	c.tables[o] = nil // for a table that leads to itself
	src, file, spec := c.table.variable(o)
	if spec == nil {
		return nil
	}
	pos := spec.Pos()
	if problem := c.changes(o); problem != "" {
		u.fail(pos, "package variable "+o.Name()+" with functions can change: "+problem)
	}
	known := &functionVar{list: !isFunctionType(o.Type()) && !isFunctionStruct(o.Type()), mapped: isFunctionMap(o.Type()), null: true}
	if len(spec.Values) == 0 {
		if !known.list {
			known.elements = []*functionValue{{}}
		}
		if isFunctionStruct(o.Type()) {
			return nil
		}
		c.tables[o] = known
		c.variables[o.Pkg().Path()+"."+o.Name()] = true
		return known
	}
	value := spec.Values[slices.IndexFunc(spec.Names, func(id *ast.Ident) bool { return src.info.Defs[id] == o })]
	decl := &ast.FuncDecl{Name: &ast.Ident{NamePos: pos, Name: o.Name()}, Type: &ast.FuncType{Func: pos, Params: &ast.FieldList{Opening: pos, Closing: pos}},
		Body: &ast.BlockStmt{Lbrace: pos, List: []ast.Stmt{&ast.DeclStmt{Decl: &ast.GenDecl{TokPos: pos, Tok: token.VAR, Specs: []ast.Spec{spec}}}}, Rbrace: spec.End()}}
	src.files[decl] = file
	n := &copyUnit{c: c, src: src, decl: decl, node: decl, pkg: c.packageOf(o.Pkg()), name: o.Name()}
	n.start()
	n.roots = []ast.Expr{value}
	switch {
	case known.mapped:
		known = n.functionMap(value)
	case known.list:
		known = n.list(value)
	default:
		known = nil
		if v := n.value(value, true); v != nil {
			known = &functionVar{elements: []*functionValue{v}}
		}
	}
	if known == nil || len(n.pending) != 0 || len(known.elements) > maxTableEntries {
		return nil
	}
	for _, e := range known.captures() {
		if !e.stable || e.from != nil || e.ref || e.part != nil {
			u.fail(pos, "package variable "+o.Name()+" has a function that keeps a value which is not a constant")
		}
	}
	known.lend()
	c.tables[o] = known
	c.variables[o.Pkg().Path()+"."+o.Name()] = true
	return known
}

// holdsTable reports whether t is a function, a struct with functions, or a list
// or map of them.
func holdsTable(t types.Type) bool {
	return holdsFunctions(t) || isFunctionStruct(t) || isStructList(t) || isFunctionMap(t)
}

// variable returns the declaration of a package variable that no other one shares
// its value with, or nil.
func (t *sourceTable) variable(o *types.Var) (*packageSource, *ast.File, *ast.ValueSpec) {
	src := t.packages[o.Pkg()]
	if src == nil {
		return nil, nil, nil
	}
	src.prepare()
	for _, file := range src.syntax {
		if !within(file, o.Pos()) {
			continue
		}
		for _, d := range file.Decls {
			decl, ok := d.(*ast.GenDecl)
			if !ok || decl.Tok != token.VAR || !within(decl, o.Pos()) {
				continue
			}
			for _, s := range decl.Specs {
				spec := s.(*ast.ValueSpec)
				if within(spec, o.Pos()) && (len(spec.Values) == 0 || len(spec.Values) == len(spec.Names)) {
					return src, file, spec
				}
			}
		}
	}
	return nil, nil, nil
}

// changes says what can change the package variable o. It is empty for a variable
// that only its declaration sets.
func (g *graph) changes(prog *ssa.Program, o *types.Var) string {
	pkg := prog.Package(o.Pkg())
	if pkg == nil {
		return "its package could not be read"
	}
	v, ok := pkg.Members[o.Name()].(*ssa.Global)
	if !ok {
		return "its package could not be read"
	}
	if _, problem := g.variable(v); problem != "" && problem != "its declaration does not give it a constant" {
		return problem
	}
	if by := g.errors.sources.changedBy(o); by != "" {
		return "package " + by + " can change it"
	}
	return ""
}

// readsTables notes that the model has functions from these package variables.
func (p *Program) readsTables(names []string) {
	if len(names) == 0 {
		return
	}
	p.Erased |= erasedTable
	p.Variables = slices.Compact(slices.Sorted(slices.Values(slices.Concat(p.Variables, names))))
}
