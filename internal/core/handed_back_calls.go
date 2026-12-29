package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// handedArg is an argument of a call, or the receiver of a method.
type handedArg struct {
	held
	t   types.Type // of the parameter
	pos ast.Expr
}

// call writes a call and returns its results. asks has a bit for each slice
// result that the caller compares with nil.
func (u *handedUnit) call(x *ast.CallExpr, asks int) []held {
	info := u.src.info
	fun := ast.Unparen(x.Fun)
	if info.Types[x.Fun].IsType() {
		return []held{u.convert(x)}
	}
	if id, ok := fun.(*ast.Ident); ok {
		if b, ok := info.Uses[id].(*types.Builtin); ok {
			return u.builtin(x, b.Name())
		}
	}
	base := callee(x)
	id, _ := base.(*ast.Ident)
	sel, _ := base.(*ast.SelectorExpr)
	if sel != nil {
		id = sel.Sel
	}
	if id == nil {
		u.fail(x.Pos(), "call of a function value")
	}
	fn, _ := info.Uses[id].(*types.Func)
	sig, _ := u.typeOf(x.Fun).Underlying().(*types.Signature)
	if fn == nil || sig == nil {
		u.fail(x.Pos(), "call of a function value")
	}
	var targs []types.Type
	for t := range info.Instances[id].TypeArgs.Types() {
		targs = append(targs, u.solid(t))
	}
	start := len(u.accesses)
	steady := u.steady
	defer func() { u.steady = steady }()

	var args []handedArg
	dynamic := false
	if sel != nil && info.Selections[sel] != nil {
		if info.Selections[sel].Kind() != types.MethodVal {
			u.fail(x.Pos(), "call of a method by its type")
		}
		recv, f := u.receiver(sel, fn)
		dynamic = types.IsInterface(f.Signature().Recv().Type())
		if named := ownerOf(f.Signature().Recv().Type()); named != nil && named.TypeArgs().Len() != 0 {
			for t := range named.TypeArgs().Types() {
				targs = append(targs, u.solid(t))
			}
		}
		fn = f
		args = append(args, recv)
	}
	if !dynamic {
		if out, ok := u.knownCall(x, fn); ok {
			return out
		}
	}
	u.steady = steady || !dynamic && u.h.follows(fn.Pkg())
	if len(x.Args) == 1 && sig.Params().Len() > 1 {
		u.fail(x.Pos(), "call with the results of another call")
	}
	for i, e := range x.Args {
		pt := sig.Params().At(min(i, sig.Params().Len()-1)).Type()
		if sig.Variadic() && i >= sig.Params().Len()-1 && !x.Ellipsis.IsValid() {
			pt = pt.Underlying().(*types.Slice).Elem()
		}
		args = append(args, handedArg{u.peek(e), pt, e})
	}

	special := false
	forms := make([]form, len(args))
	texts := make([]string, len(args))
	for i := range args {
		a := &args[i]
		if dynamic || !u.h.canFollow(fn) {
			forms[i], texts[i] = plain(a.t), u.plain(a.held, a.t, a.pos.Pos())
			continue
		}
		forms[i], texts[i] = u.bind(&a.held, a.t, a.pos.Pos())
		if e, ok := a.pos.(ast.Expr); ok {
			forms[i].size = asks != 0 && forms[i].kind == plainForm && u.aboveZero(e)
		}
		if forms[i].kind != plainForm || forms[i].layout != nil {
			special = special || forms[i].kind != knownForm || i != 0 || !u.isMethodOf(fn, forms[i].known)
		}
	}
	if !dynamic && u.h.canFollow(fn) && (special || u.h.wants(fn)) {
		all, forms, texts := args, forms, texts
		if sig.Variadic() && !x.Ellipsis.IsValid() {
			all, forms, texts = u.gather(x, sig, args, forms, texts)
		}
		if !special {
			if out := u.h.maybe(func() *handedFunc { return u.h.instance(fn, forms, targs, asks, x.Pos()) }); out != nil {
				return u.enter(x, fn, out, all, texts, start)
			}
		} else {
			return u.enter(x, fn, u.h.instance(fn, forms, targs, asks, x.Pos()), all, texts, start)
		}
	}
	return u.outside(x, fn, sig, args, targs)
}

func (u *handedUnit) isMethodOf(fn *types.Func, o types.Object) bool {
	return o != nil && fn.Signature().Recv() != nil && types.Identical(fn.Signature().Recv().Type(), o.Type())
}

// gather puts the last arguments of a call of f(xs ...T) in a list.
func (u *handedUnit) gather(x *ast.CallExpr, sig *types.Signature, args []handedArg, forms []form, texts []string) ([]handedArg, []form, []string) {
	last := sig.Params().Len() - 1
	n := len(args) - max(0, len(x.Args)-last)
	t := u.solid(sig.Params().At(last).Type())
	for i := n; i < len(args); i++ {
		if forms[i].kind != plainForm || forms[i].layout != nil {
			u.fail(args[i].pos.Pos(), "a value that changes in a list of arguments")
		}
		u.escape(args[i].held, args[i].pos.Pos())
	}
	list := held{text: u.h.typeName(t) + "{" + strings.Join(texts[n:], ", ") + "}", form: plain(t), fresh: true, nonNil: true}
	if n == len(args) {
		list = held{text: "nil", form: plain(t), null: true}
	}
	return append(args[:n:n], handedArg{list, t, x}), append(forms[:n:n], list.form), append(texts[:n:n], list.text)
}

// checkAlone makes sure that a function that changes the argument i cannot see the
// change in another argument.
func (u *handedUnit) checkAlone(args []handedArg, forms []form, i int) {
	at := args[i].base()
	if at == nil {
		return
	}
	for j, b := range args {
		if j == i || forms[j].kind == knownForm || b.null {
			continue
		}
		pointer := forms[j].kind != plainForm || forms[j].layout != nil || leadsOn(forms[j].t)
		if to := b.base(); pointer && to != nil && holdsPlace(at.text, to.text) || at.loose && (pointer || leadsOn(forms[j].t)) {
			u.fail(b.pos.Pos(), "call that gets a struct that it changes twice")
		}
	}
}

// leadsOn reports whether a value of the type t can hold a pointer.
func leadsOn(t types.Type) bool {
	switch t := t.Underlying().(type) {
	case *types.Basic:
		return false
	case *types.Slice:
		return leadsOn(t.Elem())
	case *types.Array:
		return leadsOn(t.Elem())
	case *types.Struct:
		for v := range t.Fields() {
			if leadsOn(v.Type()) {
				return true
			}
		}
		return false
	}
	return true
}

// holdsPlace reports whether one of two variables or fields holds the other.
func holdsPlace(a, b string) bool {
	return a == b || strings.HasPrefix(a, b+".") || strings.HasPrefix(b, a+".")
}

// maybe is nil if the function has no such form.
func (h *handed) maybe(f func() *handedFunc) (out *handedFunc) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(handedError); !ok {
				panic(r)
			}
			out = nil
		}
	}()
	return f()
}

// canFollow reports whether a function can get the new form.
func (h *handed) canFollow(f *types.Func) bool {
	_, decl := h.table.declaration(f)
	return decl != nil && h.follows(f.Pkg())
}

// wants reports whether a function gets the new form even if its arguments are
// like those in the source.
func (h *handed) wants(f *types.Func) bool {
	if recv := f.Signature().Recv(); recv != nil && isBuilder(recv.Type()) {
		return false
	}
	for v := range f.Signature().Results().Variables() {
		if structPointer(v.Type()) != nil {
			return true
		}
	}
	if !sameModule(f.Pkg(), h.root.Pkg()) {
		return h.table.handsOver(f)
	}
	return h.table.changesArguments(f)
}

// receiver finds the method that sel calls and the value that it gets.
func (u *handedUnit) receiver(sel *ast.SelectorExpr, fn *types.Func) (handedArg, *types.Func) {
	s := u.src.info.Selections[sel]
	var v held
	if p := u.placeOf(sel.X); p != nil {
		v = held{text: p.text, form: p.form, at: p}
		if p.text == p.slot.text {
			v.alone = p.slot.alone
		}
		if p.slot.root().gone {
			u.fail(sel.Pos(), "use of a struct that is a part of another one")
		}
	} else {
		v = u.peek(sel.X)
	}
	path := s.Index()
	v = u.along(v, path[:len(path)-1], sel.Pos())
	for types.IsInterface(fn.Signature().Recv().Type()) {
		var dynamic types.Type
		switch v.form.kind {
		case stateForm:
			dynamic = types.NewPointer(v.form.t)
		case structForm:
			dynamic = v.form.t
		case knownForm:
			dynamic = v.form.known.Type()
		default:
			if !types.IsInterface(v.form.t) {
				dynamic = v.form.t
			}
		}
		if dynamic == nil {
			break
		}
		m, path, _ := types.LookupFieldOrMethod(dynamic, true, fn.Pkg(), fn.Name())
		f, ok := m.(*types.Func)
		if !ok {
			u.fail(sel.Pos(), "method of this value")
		}
		v = u.along(v, path[:len(path)-1], sel.Pos())
		fn = f
	}
	recv := fn.Signature().Recv().Type()
	if types.IsInterface(recv) {
		return handedArg{v, recv, sel.X}, fn
	}
	recv = u.solid(recv)
	pointer := isPointerType(recv)
	have := v.form.kind == stateForm || v.form.kind == plainForm && isPointerType(v.form.t)
	switch {
	case pointer && !have:
		if v.at == nil || v.form.kind == knownForm {
			u.fail(sel.Pos(), "method of a value without an address")
		}
		v.form = form{kind: stateForm, t: v.form.t, layout: v.form.layout}
	case !pointer && have:
		if v.at != nil {
			p := u.behind(v.at, sel.Pos())
			v = held{text: p.text, form: p.form, at: p}
		} else if v.form.kind == stateForm {
			v.form = v.form.pointee()
		} else {
			f := form{t: v.form.t.Underlying().(*types.Pointer).Elem()}
			if v.form.layout != nil {
				f.kind, f.layout = structForm, v.form.layout
			}
			v = held{text: "(*" + v.text + ")", form: f}
		}
	}
	return handedArg{v, recv, sel.X}, fn
}

// along follows embedded fields.
func (u *handedUnit) along(v held, path []int, pos token.Pos) held {
	for _, i := range path {
		v = u.member(v, i, pos)
	}
	return v
}

// outside writes a call of a function as it is in the source.
func (u *handedUnit) outside(x *ast.CallExpr, fn *types.Func, sig *types.Signature, args []handedArg, targs []types.Type) []held {
	var texts []string
	recv := ""
	for i, a := range args {
		if a.form.kind == knownForm && a.form.known != nil {
			texts = append(texts, u.h.object(a.form.known))
		} else {
			texts = append(texts, u.plain(a.held, a.t, a.pos.Pos()))
		}
		if a.at != nil && a.form.kind == plainForm {
			u.touch(a.at.slot, false, x.Pos())
		}
		if !u.h.table.onlyLooks(fn, i) {
			u.escape(a.held, a.pos.Pos())
		}
	}
	name := ""
	if fn.Signature().Recv() != nil {
		recv, texts = texts[0], texts[1:]
		name = "(" + recv + ")." + fn.Name()
	} else {
		name = u.h.object(fn)
		if len(targs) != 0 {
			var list []string
			for _, t := range targs {
				list = append(list, u.h.typeName(t))
			}
			name += "[" + strings.Join(list, ", ") + "]"
		}
	}
	text := name + "(" + strings.Join(texts, ", ")
	if x.Ellipsis.IsValid() {
		text += "..."
	}
	text += ")"
	n := sig.Results().Len()
	if n == 1 {
		t := sig.Results().At(0).Type()
		return []held{{text: text, form: plain(t), nonNil: createsError(fn)}}
	}
	if n == 0 {
		u.line("%s", text)
		return nil
	}
	out := make([]held, n)
	names := make([]string, n)
	for i := range out {
		names[i] = u.h.name("t")
		out[i] = held{text: names[i], form: plain(sig.Results().At(i).Type())}
	}
	u.line("%s := %s", strings.Join(names, ", "), text)
	return out
}

// enter calls a function in the new form and gives the variables of the caller
// what it hands back.
func (u *handedUnit) enter(x *ast.CallExpr, fn *types.Func, f *handedFunc, args []handedArg, texts []string, start int) []held {
	pos := x.Pos()
	back := map[int]bool{}
	for _, i := range f.back {
		back[i] = true
	}
	for i := range args {
		a := &args[i]
		if a.form.kind == plainForm && a.at != nil && a.alone && a.at.text == a.at.slot.text && f.forms[i].kind == plainForm && isPointerType(a.form.t) && u.h.table.changesPointer(fn, i) {
			u.wantStruct(a.at.slot, pos)
		}
		if a.at != nil && a.form.kind != stateForm {
			u.touch(a.at.slot, false, pos)
		}
		u.checkNeeds(f.needs[i], a, a.pos.Pos())
		if f.filled[i] {
			u.checkFill(a, args, i)
		} else if !u.h.table.onlyLooks(fn, i) && f.forms[i].kind == plainForm {
			u.escape(a.held, a.pos.Pos())
		}
	}
	for i := range args {
		if back[i] {
			u.checkAlone(args, f.forms, i)
		}
	}
	u.seal(start)
	var results []string
	for i := range f.forms {
		if f.forms[i].kind != knownForm {
			results = append(results, texts[i])
		}
	}
	text := f.name + "(" + strings.Join(results, ", ")
	if fn.Signature().Variadic() {
		text += "..."
	}
	text += ")"

	var names []string
	handed := map[int]string{}
	for _, i := range f.back {
		if args[i].at == nil && len(args[i].moves) == 0 && args[i].window == nil {
			names = append(names, "_")
			continue
		}
		handed[i] = u.h.name("t")
		names = append(names, handed[i])
	}
	out := make([]held, len(f.results))
	for i, r := range f.results {
		out[i] = held{form: r.form, fresh: r.fresh, owned: r.owned, nonNil: r.kind == stateForm || r.kind == structForm, alone: r.alone, known: r.known}
		if r.kind == knownForm {
			continue
		}
		name := u.h.name("t")
		names = append(names, name)
		out[i].text = name
		if r.isNil {
			out[i].isNil = u.h.name("isNil")
			names = append(names, out[i].isNil)
		}
		for _, p := range r.views {
			a := args[p.param]
			if a.at == nil {
				if len(a.views) == 0 {
					continue // Only the call had the variable.
				}
				out[i].views = append(out[i].views, a.views...)
				continue
			}
			at := *a.at
			at.text += p.path
			if p.path != "" {
				at.form = u.formAt(a.form, p.path, pos)
			}
			out[i].views = append(out[i].views, &at)
		}
	}
	used := false
	for _, n := range names {
		used = used || n != "_"
	}
	switch {
	case len(names) == 0:
		u.line("%s", text)
	case !used:
		u.line("%s = %s", strings.Join(names, ", "), text)
	default:
		u.line("%s := %s", strings.Join(names, ", "), text)
	}

	for i := range args {
		a := &args[i]
		if m, ok := f.moves[i]; ok {
			out[m.result].moves = append(out[m.result].moves, u.moveOut(a.held, m.path, pos)...)
			continue
		}
		if !back[i] {
			for _, m := range a.moves {
				m.slot.gone = false
				u.kill(&handedPlace{slot: m.slot, text: m.slot.text, form: m.slot.form})
			}
			if a.at != nil && f.forms[i].kind != plainForm {
				u.afterCall(f, i, a.at.text, pathsAt(u.fresh, a.at.text))
			}
			continue
		}
		name := handed[i]
		switch {
		case f.filled[i]:
			u.fill(a, name)
		default:
			if a.at == nil {
				u.handBack(a, name, pos)
				break
			}
			u.renew(a.at.text, func() {
				had := pathsAt(u.fresh, a.at.text)
				u.handBack(a, name, pos)
				u.afterCall(f, i, a.at.text, had)
			})
		}
	}
	return out
}

// formAt is the form of a field path such as .buf.
func (u *handedUnit) formAt(f form, path string, pos token.Pos) form {
	for _, name := range strings.Split(strings.TrimPrefix(path, "."), ".") {
		if f.kind == stateForm {
			f = f.pointee()
		}
		s := structOf(f.t)
		found := false
		if s != nil {
			for i := range s.NumFields() {
				if s.Field(i).Name() == name {
					f, found = f.field(i), true
					break
				}
			}
		}
		if !found {
			u.fail(pos, "result that shares memory with an argument")
		}
	}
	return f
}

// checkFill makes sure that a call can fill the argument i.
func (u *handedUnit) checkFill(a *handedArg, args []handedArg, i int) {
	pos := a.pos.Pos()
	base := a.at
	if a.window != nil {
		base = a.window.base
	}
	if base == nil {
		if !a.fresh || len(a.views) != 0 {
			u.fail(pos, "call that fills a slice whose memory something else can share")
		}
		return
	}
	if base.through && base.form.kind != listForm && !u.isAlone(base.text) || !u.isFresh(base) {
		u.fail(pos, "call that fills a slice whose memory something else can share")
	}
	for j, other := range args {
		if j == i || !sharesMemory(other.t) {
			continue
		}
		if other.at != nil && samePart(other.at.text, base.text) {
			u.fail(pos, "call that gets the slice that it fills twice")
		}
		for _, v := range other.views {
			if samePart(v.text, base.text) {
				u.fail(pos, "call that gets the slice that it fills twice")
			}
		}
	}
}

// samePart reports whether one of two places is a part of the other.
func samePart(a, b string) bool {
	a, b = pathOf(a), pathOf(b)
	if len(a) > len(b) {
		a, b = b, a
	}
	return strings.HasPrefix(b, a) && (len(a) == len(b) || b[len(a)] == '.' || b[len(a)] == '[')
}

// fill puts the elements in name into the slice or array that a stands for.
func (u *handedUnit) fill(a *handedArg, name string) {
	base, lo, hi := a.at, "", ""
	if a.window != nil {
		base, lo, hi = a.window.base, a.window.lo, a.window.hi
	}
	if base == nil {
		return
	}
	u.replace(base, name, lo, hi, a.pos.Pos())
}

func (a *handedArg) base() *handedPlace {
	if a.window != nil {
		return a.window.base
	}
	return a.at
}

// replace gives the elements of base from lo to hi new values.
func (u *handedUnit) replace(base *handedPlace, name, lo, hi string, pos token.Pos) {
	text := name
	if lo != "" || hi != "" || u.h.nils {
		text = u.h.noneOf(u.h.text(base.form), base.text, lo)
		text = "append(" + text + ", " + name + "...)"
		if hi != "" {
			text = "append(" + text + ", " + base.text + "[" + hi + ":]...)"
		}
	}
	u.line("%s = %s", base.text, u.writable(base, text))
	u.filledAt(base, pos)
	for _, l := range u.loops {
		l.replaced[base.text] = true
	}
}

// writable copies text, a slice, if the function writes to elements of base. The
// models allow this for a new slice only.
func (u *handedUnit) writable(base *handedPlace, text string) string {
	if base.text != base.slot.text || !u.stores[base.slot.obj] {
		return text
	}
	return u.h.copyOf(u.h.text(base.form), text)
}

// filledAt notes that the elements of base have changed.
func (u *handedUnit) filledAt(base *handedPlace, pos token.Pos) {
	// The new code has a new slice at base. A caller must not have another name
	// for the old one, which would keep the old elements.
	u.require(base.text)
	s := base.slot
	if s.param >= 0 && s.text == base.text && s.form.kind == plainForm {
		if u.fn == u.h.root && !u.h.own[s.param] {
			u.fail(pos, "write to the elements of an argument")
		}
		s.filled = true
		u.touch(s, true, pos)
	} else {
		u.change(base, base.through, pos)
	}
	for _, l := range u.loops {
		l.filled[base.text] = true
	}
}

// wantStruct starts again with a variable that holds the struct itself.
func (u *handedUnit) wantStruct(s *handedSlot, pos token.Pos) {
	if s.obj == nil || s.param >= 0 || u.states[s.obj] {
		u.fail(pos, "change of a struct behind a pointer")
	}
	u.states[s.obj] = true
	panic(handedAgain{})
}

func (u *handedUnit) convert(x *ast.CallExpr) held {
	t := u.typeOf(x.Fun)
	v := u.peek(x.Args[0])
	if types.IsInterface(t) {
		f, text := u.bind(&v, t, x.Pos())
		if f.kind != plainForm || f.layout != nil {
			v.form = f
			return v
		}
		u.escape(v, x.Pos())
		return held{text: u.h.typeName(t) + "(" + text + ")", form: plain(t), nonNil: !v.null}
	}
	text := u.plain(v, t, x.Pos())
	out := held{text: u.h.typeName(t) + "(" + text + ")", form: plain(t), nonNil: v.nonNil}
	if v.null {
		out.null, out.fresh = true, true
		return out
	}
	_, fromList := v.form.t.Underlying().(*types.Slice)
	_, toList := t.Underlying().(*types.Slice)
	switch {
	case isString(t):
	case toList && !fromList:
		out.fresh = true
	default:
		u.escape(v, x.Pos())
	}
	return out
}

func (u *handedUnit) builtin(x *ast.CallExpr, name string) []held {
	t := u.typeOf(x)
	one := func(v held) []held { return []held{v} }
	switch name {
	case "len", "cap":
		v := u.peek(x.Args[0])
		if v.form.kind != plainForm && v.form.kind != listForm || v.form.layout != nil {
			u.fail(x.Pos(), "%s of this value", name)
		}
		return one(held{text: name + "(" + v.text + ")", form: plain(t)})
	case "append":
		base := u.peek(x.Args[0])
		if s := base.at; s != nil && s.slot.param >= 0 && s.slot.text == s.text {
			s.slot.extended = true
		}
		texts := []string{u.plain(base, t, x.Pos())}
		if base.null {
			texts[0] = u.h.typeName(t) + "(nil)"
		}
		elem := t.Underlying().(*types.Slice).Elem()
		for _, e := range x.Args[1:] {
			if x.Ellipsis.IsValid() {
				v := u.peek(e)
				if sharesMemory(elem) {
					u.escape(v, e.Pos())
				}
				texts = append(texts, u.plain(v, u.typeOf(e), e.Pos())+"...")
			} else {
				texts = append(texts, u.value(e, elem))
			}
		}
		out := held{text: "append(" + strings.Join(texts, ", ") + ")", form: plain(t), views: base.views}
		if base.at != nil {
			out.views = append(out.views[:len(out.views):len(out.views)], base.at)
		}
		out.fresh = base.fresh && base.at == nil && len(base.views) == 0
		return one(out)
	case "make", "new", "min", "max":
		if name == "new" {
			return one(u.newValue(x))
		}
		texts := []string{}
		for _, e := range x.Args {
			if u.src.info.Types[e].IsType() {
				texts = append(texts, u.h.typeName(u.typeOf(e)))
			} else {
				texts = append(texts, u.glance(e))
			}
		}
		return one(held{text: name + "(" + strings.Join(texts, ", ") + ")", form: plain(t), fresh: true, nonNil: true})
	case "panic":
		u.line("panic(%s)", u.value(x.Args[0], u.typeOf(x.Args[0])))
		return nil
	case "delete", "clear":
		var texts []string
		for _, e := range x.Args {
			v := u.peek(e)
			if v.at != nil && v.at.slot.param >= 0 {
				if _, m := v.form.t.Underlying().(*types.Map); !m {
					u.fail(x.Pos(), "%s of an argument", name)
				}
			}
			texts = append(texts, u.plain(v, u.typeOf(e), e.Pos()))
		}
		u.line("%s(%s)", name, strings.Join(texts, ", "))
		return nil
	case "copy":
		return one(u.copyCall(x))
	}
	u.fail(x.Pos(), "%s in a function that changes its arguments", name)
	return nil
}

func (u *handedUnit) newValue(x *ast.CallExpr) held {
	t := u.typeOf(x).Underlying().(*types.Pointer).Elem()
	if !u.src.info.Types[x.Args[0]].IsType() {
		u.fail(x.Pos(), "new with a value")
	}
	f := u.h.emptyForm(t, nil, x.Pos())
	return held{text: u.h.zero(f, x.Pos()), form: form{kind: stateForm, t: t, layout: f.layout}, literal: structOf(t) != nil, nonNil: true}
}

// copyCall writes copy(dst, src). Go reads all of src before it writes, so both
// can be parts of the same slice.
func (u *handedUnit) copyCall(x *ast.CallExpr) held {
	start := len(u.accesses)
	steady := u.steady
	u.steady = true
	dst := handedArg{u.peek(x.Args[0]), u.typeOf(x.Args[0]), x.Args[0]}
	src := u.peek(x.Args[1])
	u.steady = steady
	from := u.plain(src, u.typeOf(x.Args[1]), x.Pos())
	if src.at == nil {
		from = u.temp(from)
	}
	n := u.h.name("n")
	u.line("%s := min(len(%s), len(%s))", n, dst.text, from)
	u.seal(start)
	base := dst.at
	lo := ""
	if dst.window != nil {
		base, lo = dst.window.base, dst.window.lo
	}
	out := held{text: n, form: plain(types.Typ[types.Int])}
	if base == nil {
		if !dst.fresh || len(dst.views) != 0 {
			u.fail(x.Pos(), "copy into a slice whose memory something else can share")
		}
		return out
	}
	if !u.isFresh(base) {
		u.fail(x.Pos(), "copy into a slice whose memory something else can share")
	}
	text := u.h.noneOf(u.h.text(base.form), base.text, lo)
	end := n
	if lo != "" {
		end = lo + "+" + n
	}
	text = "append(" + text + ", " + from + "[:" + n + "]...)"
	text = "append(" + text + ", " + base.text + "[" + end + ":]...)"
	u.line("%s = %s", base.text, u.writable(base, text))
	u.filledAt(base, x.Pos())
	for _, l := range u.loops {
		l.replaced[base.text] = true
	}
	return out
}

// onlyLooks reports whether f does nothing with its argument i but read
// elements, so that the slice has no other name after the call. The receiver
// counts as an argument.
func (t *sourceTable) onlyLooks(f *types.Func, i int) bool {
	src, decl := t.declaration(f)
	if decl == nil {
		return false
	}
	return t.looksAt(src, decl, argumentOf(src, decl, i))
}

func (t *sourceTable) looksAt(src *packageSource, decl *ast.FuncDecl, o types.Object) bool {
	if o == nil || o.Name() == "_" {
		return true
	}
	if known, ok := t.looks[o]; ok {
		return known
	}
	if t.looks == nil {
		t.looks = map[types.Object]bool{}
	}
	t.looks[o] = false // for a recursive call
	ok := true
	inspectParents(decl.Body, func(n ast.Node, parents []ast.Node) {
		id, isIdent := n.(*ast.Ident)
		if !isIdent || src.info.Uses[id] != o || !ok {
			return
		}
		at := ast.Expr(id)
		for i := len(parents) - 1; i >= 0; i-- {
			switch x := parents[i].(type) {
			case *ast.ParenExpr:
				at = x
				continue
			case *ast.SliceExpr:
				if x.X != at {
					return
				}
				at = x
				continue
			case *ast.IndexExpr:
				if x.X == at && sharesMemory(src.info.TypeOf(x)) {
					ok = false
				}
				return
			case *ast.RangeStmt:
				if x.X != at || x.Value != nil && sharesMemory(src.info.TypeOf(x.Value)) {
					ok = false
				}
				return
			case *ast.BinaryExpr:
				return
			case *ast.CallExpr:
				if src.info.Types[x.Fun].IsType() {
					ok = isString(src.info.TypeOf(x))
					return
				}
				if fun, isIdent := ast.Unparen(x.Fun).(*ast.Ident); isIdent {
					if b, isBuiltin := src.info.Uses[fun].(*types.Builtin); isBuiltin {
						ok = b.Name() == "len" || b.Name() == "copy" || b.Name() == "append" && x.Args[0] != at && !holdsElements(src.info.TypeOf(at))
						return
					}
				}
				g := staticFunction(src.info, callee(x))
				if g == nil {
					ok = false
					return
				}
				shift := 0
				if g.Signature().Recv() != nil {
					shift = 1
				}
				for j, e := range x.Args {
					if e == at && !t.onlyLooks(g, j+shift) {
						ok = false
					}
				}
				return
			default:
				ok = false
				return
			}
		}
	})
	t.looks[o] = ok
	return ok
}

// holdsElements reports whether copies of the elements of a slice share memory
// with them.
func holdsElements(t types.Type) bool {
	s, ok := t.Underlying().(*types.Slice)
	return ok && sharesMemory(s.Elem())
}

// changesPointer reports whether f may write to the struct that its argument i
// points to.
func (t *sourceTable) changesPointer(f *types.Func, i int) bool {
	src, decl := t.declaration(f)
	if decl == nil {
		return true
	}
	o := argumentOf(src, decl, i)
	if o == nil {
		return false
	}
	if known, ok := t.changes[o]; ok {
		return known
	}
	if t.changes == nil {
		t.changes = map[types.Object]bool{}
	}
	t.changes[o] = true // for a recursive call
	found := false
	about := func(e ast.Expr) bool {
		for {
			switch x := ast.Unparen(e).(type) {
			case *ast.SelectorExpr:
				e = x.X
			case *ast.StarExpr:
				e = x.X
			case *ast.IndexExpr:
				e = x.X
			case *ast.SliceExpr:
				e = x.X
			case *ast.UnaryExpr:
				if x.Op != token.AND {
					return false
				}
				e = x.X
			case *ast.Ident:
				return src.info.Uses[x] == o
			default:
				return false
			}
		}
	}
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.AssignStmt:
			for _, e := range x.Lhs {
				if _, whole := ast.Unparen(e).(*ast.Ident); !whole && about(e) {
					found = true
				}
			}
		case *ast.IncDecStmt:
			found = found || about(x.X)
		case *ast.UnaryExpr:
			found = found || x.Op == token.AND && about(x)
		case *ast.CallExpr:
			g := staticFunction(src.info, callee(x))
			shift := 0
			if sel, ok := callee(x).(*ast.SelectorExpr); ok && src.info.Selections[sel] != nil && g != nil {
				shift = 1
				recv := g.Signature().Recv().Type()
				if about(sel.X) && (types.IsInterface(recv) || isPointerType(recv) && t.changesPointer(g, 0)) {
					found = true
				}
			}
			for j, e := range x.Args {
				if !about(e) {
					continue
				}
				switch src.info.TypeOf(e).Underlying().(type) {
				case *types.Pointer, *types.Interface, *types.Slice:
					found = found || g == nil || t.changesPointer(g, j+shift)
				}
			}
		}
		return !found
	})
	t.changes[o] = found
	return found
}

// argumentOf returns the parameter i of a function, whose receiver counts too.
func argumentOf(src *packageSource, decl *ast.FuncDecl, i int) types.Object {
	n := 0
	for _, list := range []*ast.FieldList{decl.Recv, decl.Type.Params} {
		if list == nil {
			continue
		}
		for _, field := range list.List {
			for _, id := range field.Names {
				if n == i {
					return src.info.Defs[id]
				}
				n++
			}
			if len(field.Names) == 0 {
				n++
			}
		}
	}
	return nil
}
