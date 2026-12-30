package core

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// A loop over the entries of a map often fills another map, or a list that the
// next statement sorts:
//
//	for k, v := range vals {
//		out[k] = v
//	}
//
//	keys := make([]string, len(out))
//	i := 0
//	for k := range out {
//		keys[i] = k
//		i++
//	}
//	sort.Strings(keys)
//
// The result is the same for every order of the visits, so the loop can go over
// the keys in the order of the model, see any_order.go. The conditions are:
//
// For a map, no way leaves the loop early, and the loop does one of these. The
// name of the map is nowhere else in the loop, so it is not the map of the loop.
//
//   - It reads and writes the map only at the key of the pass. Go has each key
//     once, so no pass comes near what another one does.
//   - It only stores one constant, or it only adds whole numbers, or it only
//     deletes. Then the keys may collide.
//
// Two variables can have the same map, as after b := a. The map of the loop must
// not be one that it writes to under another name, and other maps are read only
// at the key of the pass, unless they are parameters.
//
// For a list, the next statement sorts all of it by the order of the elements.
// The passes add to the end of the list or store at a counter, which goes up by one
// each time and does nothing else. So the loop writes the same places in every
// order, with the same elements, and panics in every order if there is no room.

const ownKey = "at the key"

// placed is what a loop writes to maps and lists.
type placed struct {
	maps     map[types.Object]string       // how the loop writes to each map
	apart    map[types.Object]bool         // the maps that it writes to at other keys
	lists    map[types.Object]bool         // the lists that it adds to
	counters map[types.Object]types.Object // the list of each counter
	named    map[types.Object]int          // how often these writes name each variable
	atKey    map[types.Object]int          // how often the loop uses a map at the key of the pass
}

// name counts an identifier that a checked write uses.
func (p *placed) name(o types.Object) {
	if p.named == nil {
		*p = placed{map[types.Object]string{}, map[types.Object]bool{}, map[types.Object]bool{}, map[types.Object]types.Object{}, map[types.Object]int{}, map[types.Object]int{}}
	}
	p.named[o]++
}

// writes reports whether s writes to a map or a list in one of the ways above.
func (c *orderCheck) writes(s ast.Stmt) bool {
	info := c.u.src.info
	switch x := s.(type) {
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 || x.Tok == token.DEFINE {
			return false
		}
		if at, ok := ast.Unparen(x.Lhs[0]).(*ast.IndexExpr); ok {
			how := ownKey
			if v := info.Types[x.Rhs[0]].Value; x.Tok != token.ASSIGN {
				op := token.Token(x.Tok + token.ADD - token.ADD_ASSIGN)
				if !totalOperator(op) {
					return false
				}
				if (op == token.ADD || op == token.SUB) && isWhole(info.TypeOf(at)) {
					how = "+"
				}
			} else if v != nil {
				how = "=" + info.TypeOf(x.Rhs[0]).String() + v.ExactString() // An interface also holds the type.
			} else if t := info.TypeOf(x.Rhs[0]); isEmptyStruct(t) {
				how = "=" + t.String()
			}
			return c.total(x.Rhs[0]) && c.writesMap(at, how)
		}
		// xs = append(xs, k)
		add, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
		if !ok || x.Tok != token.ASSIGN || builtinName(info, add) != "append" || add.Ellipsis.IsValid() || !samePath(info, add.Args[0], x.Lhs[0]) || !c.allTotal(add.Args[1:]) {
			return false
		}
		o := c.sortedList(x.Lhs[0])
		if o == nil || c.placed.counted(o) {
			return false
		}
		c.placed.name(o) // The other name is on the left, see unread.
		c.placed.lists[o] = true
		return true
	case *ast.IncDecStmt:
		at, ok := ast.Unparen(x.X).(*ast.IndexExpr)
		return ok && isWhole(info.TypeOf(at)) && c.writesMap(at, "+")
	case *ast.ExprStmt:
		call, ok := ast.Unparen(x.X).(*ast.CallExpr)
		return ok && builtinName(info, call) == "delete" && c.writesMap(&ast.IndexExpr{X: call.Args[0], Index: call.Args[1]}, "delete")
	}
	return false
}

func isWhole(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0
}

func isEmptyStruct(t types.Type) bool {
	s, ok := t.Underlying().(*types.Struct)
	return ok && s.NumFields() == 0
}

// writesMap notes a write to a map at the place at.
func (c *orderCheck) writesMap(at *ast.IndexExpr, how string) bool {
	o := c.outer(at.X)
	if o == nil {
		return false
	}
	m, ok := o.Type().Underlying().(*types.Map)
	if !ok || !foundAgain(m.Key()) || !c.total(at.Index) || !c.u.apart(o, c.loop.X) {
		return false
	}
	if _, pointers := m.Elem().Underlying().(*types.Pointer); pointers && !ownMapLoop(c.u.src.info, c.loop, c.u.decl.Body) {
		return false // map_range.go models a loop over a parameter that makes the structs.
	}
	p := &c.placed
	p.name(o)
	if old, ok := p.maps[o]; ok && old != how {
		how = ownKey
	}
	p.maps[o] = how
	if !c.atKey(at.Index) {
		p.apart[o] = true
	} else if how == "delete" {
		p.atKey[o]++ // The other uses at the key are in readsApart.
	}
	c.loose = true
	return true
}

// atKey reports whether e is the key of the pass.
func (c *orderCheck) atKey(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	key, named := c.loop.Key.(*ast.Ident)
	if !ok || !named {
		return false
	}
	info := c.u.src.info
	k, ok := info.Defs[key].(*types.Var)
	return ok && info.Uses[id] == k && c.u.keepsValue(k)
}

// apart reports whether the map in o cannot be the one that a loop over from
// visits. Only a plain copy of a variable gives the model a second name for a map
// that it can still write to, see built_maps.go.
func (u *copyUnit) apart(o types.Object, from ast.Expr) bool {
	info, ok := u.src.info, true
	named := func(e ast.Expr) types.Object {
		id, _ := ast.Unparen(e).(*ast.Ident)
		if id == nil {
			return nil
		}
		return info.ObjectOf(id)
	}
	if named(from) == o {
		return false
	}
	set := func(to, value ast.Expr) {
		if named(value) == o || named(to) == o && !newMapValue(info, value) {
			ok = false
		}
	}
	ast.Inspect(u.decl, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			if len(x.Lhs) != len(x.Rhs) {
				for _, e := range x.Lhs {
					ok = ok && named(e) != o
				}
				return true
			}
			for i, e := range x.Lhs {
				if id, blank := e.(*ast.Ident); !blank || id.Name != "_" {
					set(e, x.Rhs[i])
				}
			}
		case *ast.RangeStmt:
			for _, e := range []ast.Expr{x.Key, x.Value} {
				ok = ok && (e == nil || named(e) != o)
			}
		case *ast.ValueSpec:
			for i, id := range x.Names {
				if len(x.Values) == len(x.Names) {
					set(id, x.Values[i])
				} else if len(x.Values) != 0 {
					ok = ok && info.Defs[id] != o
				}
			}
		}
		return ok
	})
	return ok
}

// newMapValue reports whether e makes a map, or is nil.
func newMapValue(info *types.Info, e ast.Expr) bool {
	switch x := ast.Unparen(e).(type) {
	case *ast.CompositeLit:
		return true
	case *ast.CallExpr:
		_, name := libraryCall(info, x)
		return builtinName(info, x) == "make" || name == "maps.Clone"
	}
	return info.Types[e].IsNil()
}

// counted reports whether the loop stores in list o at a counter.
func (p *placed) counted(o types.Object) bool {
	for _, list := range p.counters {
		if list == o {
			return true
		}
	}
	return false
}

// sortedList returns the variable e if the statements after the loop sort it.
func (c *orderCheck) sortedList(e ast.Expr) types.Object {
	o := c.outer(e)
	if o == nil || !slices.Contains(c.sorted, o) {
		return nil
	}
	c.loose = true
	return o
}

// places checks xs[i] = e and the statement i++ after it.
func (c *orderCheck) places(s, next ast.Stmt) bool {
	x, ok := s.(*ast.AssignStmt)
	inc, up := next.(*ast.IncDecStmt)
	if !ok || !up || x.Tok != token.ASSIGN || inc.Tok != token.INC || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return false
	}
	at, ok := ast.Unparen(x.Lhs[0]).(*ast.IndexExpr)
	if !ok || !isIdent(at.Index) || !samePath(c.u.src.info, at.Index, inc.X) || !c.total(x.Rhs[0]) {
		return false
	}
	i := c.outer(at.Index)
	if i == nil || !types.Identical(i.Type(), types.Typ[types.Int]) {
		return false // A smaller number can come back to the same places.
	}
	o := c.sortedList(at.X)
	if o == nil {
		return false
	}
	c.placed.name(o)
	c.placed.name(i)
	if c.placed.lists[o] || c.changes[i] != "" {
		return false
	}
	if list := c.placed.counters[i]; list != nil && list != o || list == nil && c.placed.counted(o) {
		return false
	}
	c.placed.counters[i] = o
	return true
}

// settledWrites checks what one write does not show. The loop names each variable
// as often as named says, apart from the changes that orderCheck.unread knows.
func (c *orderCheck) settledWrites(named map[types.Object]int) bool {
	p := &c.placed
	if p.named == nil {
		return true
	}
	if len(c.exits) != 0 {
		return false // The passes until then would show in the map or in the memory of the list.
	}
	for i := range p.counters {
		if c.changes[i] != "" || named[i] != p.named[i] {
			return false
		}
	}
	for o := range p.lists {
		if p.counted(o) {
			return false
		}
	}
	if !c.readsApart() {
		return false
	}
	for o, n := range p.named {
		if _, m := p.maps[o]; m && !p.apart[o] {
			n = p.atKey[o]
		} else if p.maps[o] == ownKey {
			return false
		}
		if named[o] != n {
			return false
		}
	}
	return true
}

// readsApart checks how the loop uses maps, and counts the uses at the key of the
// pass.
func (c *orderCheck) readsApart() bool {
	info, ok := c.u.src.info, true
	ast.Inspect(c.loop.Body, func(n ast.Node) bool {
		e, expr := n.(ast.Expr)
		if !expr || !ok {
			return ok
		}
		if at, index := e.(*ast.IndexExpr); index && isIdent(at.X) && isMapType(info.TypeOf(at.X)) && c.atKey(at.Index) {
			c.placed.atKey[info.Uses[ast.Unparen(at.X).(*ast.Ident)]]++
			return false
		}
		t := info.TypeOf(e)
		if t == nil || !isMapType(t) {
			return true
		}
		id, ident := e.(*ast.Ident)
		if !ident {
			_, paren := e.(*ast.ParenExpr)
			ok = paren
			return ok
		}
		o, variable := info.Uses[id].(*types.Var)
		ok = variable && (c.placed.maps[o] != "" || c.u.input(o))
		return ok
	})
	return ok
}

// keepsValue reports whether variable o of the source has one value only.
func (u *copyUnit) keepsValue(o types.Object) bool {
	return u.uses.assigned[o] == 1 && !u.uses.shared[o]
}

// copiesAll copies a loop that only does to[k] = v as maps.Copy(to, from). It
// returns nil for other loops, and if the elements can have slices, see copyMap.
func (c *orderCheck) copiesAll() []ast.Stmt {
	u, info := c.u, c.u.src.info
	if len(c.loop.Body.List) != 1 || c.loop.Value == nil || !isIdent(c.loop.X) {
		return nil
	}
	set, ok := c.loop.Body.List[0].(*ast.AssignStmt)
	if !ok || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 {
		return nil
	}
	at, ok := ast.Unparen(set.Lhs[0]).(*ast.IndexExpr)
	value, named := ast.Unparen(set.Rhs[0]).(*ast.Ident)
	if !ok || !named || !c.atKey(at.Index) || info.Uses[value] == nil || info.Uses[value] != info.Defs[c.loop.Value.(*ast.Ident)] {
		return nil
	}
	to, isMap := u.typ(info.TypeOf(at.X), c.loop.Pos()).Underlying().(*types.Map)
	from, other := u.typ(info.TypeOf(c.loop.X), c.loop.Pos()).Underlying().(*types.Map)
	if !isMap || !other || !types.Identical(to, from) || !u.withoutSlices(to.Elem()) {
		return nil
	}
	call := &ast.CallExpr{Fun: at.X, Lparen: c.loop.For, Args: []ast.Expr{at.X, c.loop.X}, Rparen: c.loop.For}
	return []ast.Stmt{&ast.ExprStmt{X: u.helper(copyEntries, call, call.Args...)}}
}

// withoutSlices reports whether a value of type t has no slices. For an interface,
// it looks at what the function puts there or looks for.
func (u *copyUnit) withoutSlices(t types.Type) bool {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		return true
	case *types.Struct:
		for f := range x.Fields() {
			if !u.withoutSlices(f.Type()) {
				return false
			}
		}
		return true
	case *types.Interface:
		found := false
		info := u.src.info
		holds := func(e ast.Expr) {
			held := info.TypeOf(e)
			found = found || held == nil || !types.IsInterface(held) && !info.Types[e].IsNil() && !u.withoutSlices(u.typ(held, e.Pos()))
		}
		ast.Inspect(u.decl, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.TypeAssertExpr:
				if x.Type != nil {
					holds(x.Type)
				}
			case *ast.CaseClause:
				for _, e := range x.List {
					if info.Types[e].IsType() {
						holds(e)
					}
				}
			case *ast.CompositeLit:
				if m, ok := info.TypeOf(x).Underlying().(*types.Map); ok && types.IsInterface(m.Elem()) {
					for _, e := range x.Elts {
						holds(e.(*ast.KeyValueExpr).Value)
					}
				}
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if t := info.TypeOf(e); len(x.Lhs) == len(x.Rhs) && t != nil && types.IsInterface(t) {
						holds(x.Rhs[i])
					}
				}
			}
			return !found
		})
		return !found
	}
	return false
}

// isInput reports whether id names a parameter with a map.
func (u *copyUnit) isInput(id *ast.Ident) bool {
	o, ok := u.src.info.Uses[id].(*types.Var)
	return ok && u.input(o) && isMapType(u.typ(o.Type(), id.Pos()))
}

// input reports whether o is a parameter or the receiver, and keeps its value.
func (u *copyUnit) input(o *types.Var) bool {
	fields := u.decl.Type.Params.List
	if u.decl.Recv != nil {
		fields = append(slices.Clip(fields), u.decl.Recv.List...)
	}
	for _, f := range fields {
		for _, id := range f.Names {
			if u.src.info.Defs[id] == o {
				return u.keepsValue(o)
			}
		}
	}
	return false
}

// beforeSorts copies a loop over a map like anyOrder, where the statements after it
// sort lists. It returns nil if there is no such statement.
func (u *copyUnit) beforeSorts(list []ast.Stmt) []ast.Stmt {
	x, ok := list[0].(*ast.RangeStmt)
	if !ok || !isIdent(x.X) {
		return nil
	}
	var sorted []types.Object
	for _, s := range list[1:] {
		o := u.sortsList(s)
		if o == nil {
			break
		}
		sorted = append(sorted, o)
	}
	if sorted == nil {
		return nil
	}
	return u.anyOrderBefore(x, sorted)
}

// sortsList returns the local variable that s sorts by the order of its elements.
// Elements that compare as equal are then the same.
func (u *copyUnit) sortsList(s ast.Stmt) types.Object {
	info := u.src.info
	x, ok := s.(*ast.ExprStmt)
	if !ok {
		return nil
	}
	sort, ok := ast.Unparen(x.X).(*ast.CallExpr)
	if !ok || sorters[sorterOf(staticFunction(info, callee(sort)))].order != "sort" || len(sort.Args) != 1 {
		return nil
	}
	id, ok := ast.Unparen(sort.Args[0]).(*ast.Ident)
	if !ok {
		return nil
	}
	o, ok := info.Uses[id].(*types.Var)
	if !ok || !u.around(o) || isFloatList(u.typ(o.Type(), id.Pos())) {
		return nil
	}
	return o
}

// placesKeys copies
//
//	keys := make([]K, len(m))
//	i := 0
//	for k := range m {
//		keys[i] = k
//		i++
//	}
//	sort.Strings(keys)
//
// up to the sort as keys := MadeKeys(m) and i := len(m). It returns nil for other
// code. The loop can also be over the elements.
func (u *copyUnit) placesKeys(list []ast.Stmt) []ast.Stmt {
	info := u.src.info
	if len(list) < 4 {
		return nil
	}
	defined := func(s ast.Stmt) (*types.Var, ast.Expr) {
		x, ok := s.(*ast.AssignStmt)
		if !ok || x.Tok != token.DEFINE || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			return nil, nil
		}
		o, _ := info.Defs[x.Lhs[0].(*ast.Ident)].(*types.Var)
		return o, ast.Unparen(x.Rhs[0])
	}
	xs, made := defined(list[0])
	i, zero := defined(list[1])
	loop, ok := list[2].(*ast.RangeStmt)
	if xs == nil || i == nil || !ok || loop.Tok != token.DEFINE || len(loop.Body.List) != 2 || !isIdent(loop.X) || u.sortsList(list[3]) != xs {
		return nil
	}
	if v := info.Types[zero].Value; v == nil || v.Kind() != constant.Int || constant.Sign(v) != 0 || !types.Identical(i.Type(), types.Typ[types.Int]) {
		return nil
	}
	call, ok := made.(*ast.CallExpr)
	if !ok || builtinName(info, call) != "make" || len(call.Args) != 2 {
		return nil
	}
	size, ok := ast.Unparen(call.Args[1]).(*ast.CallExpr)
	if !ok || builtinName(info, size) != "len" || !samePath(info, size.Args[0], loop.X) {
		return nil
	}
	m, ok := info.Uses[ast.Unparen(loop.X).(*ast.Ident)].(*types.Var)
	if !ok || !u.around(m) || !isMapType(u.typ(m.Type(), loop.X.Pos())) {
		return nil
	}
	named := func(e ast.Expr) types.Object {
		id, ok := e.(*ast.Ident)
		if !ok || id.Name == "_" {
			return nil
		}
		return info.Defs[id]
	}
	name, kept := madeKeys, named(loop.Key)
	if kept == nil {
		name, kept = madeValues, named(loop.Value)
	} else if named(loop.Value) != nil {
		return nil
	}
	set, ok := loop.Body.List[0].(*ast.AssignStmt)
	inc, up := loop.Body.List[1].(*ast.IncDecStmt)
	if kept == nil || !ok || !up || inc.Tok != token.INC || set.Tok != token.ASSIGN || len(set.Lhs) != 1 || len(set.Rhs) != 1 {
		return nil
	}
	uses := func(e ast.Expr, o types.Object) bool {
		id, ok := ast.Unparen(e).(*ast.Ident)
		return ok && info.Uses[id] == o
	}
	at, ok := ast.Unparen(set.Lhs[0]).(*ast.IndexExpr)
	if !ok || !uses(at.X, xs) || !uses(at.Index, i) || !uses(inc.X, i) || !uses(set.Rhs[0], kept) {
		return nil
	}
	t, ok := types.Unalias(xs.Type()).(*types.Slice)
	if !ok || !types.Identical(t.Elem(), kept.Type()) || holdsCap(info, u.decl) {
		return nil
	}
	return []ast.Stmt{
		&ast.AssignStmt{Lhs: []ast.Expr{u.expr(list[0].(*ast.AssignStmt).Lhs[0])}, TokPos: list[0].Pos(), Tok: token.DEFINE, Rhs: []ast.Expr{u.helper(name, call, loop.X)}},
		&ast.AssignStmt{Lhs: []ast.Expr{u.expr(list[1].(*ast.AssignStmt).Lhs[0])}, TokPos: list[1].Pos(), Tok: token.DEFINE, Rhs: []ast.Expr{u.expr(size)}},
	}
}

// holdsCap reports whether the code asks for the capacity of a slice. The list of
// MadeKeys can have another one than the code gives it.
func holdsCap(info *types.Info, decl *ast.FuncDecl) bool {
	found := false
	ast.Inspect(decl, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		found = found || ok && builtinName(info, c) == "cap"
		return !found
	})
	return found
}
