package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"strings"
)

// A method often appends to a slice in its struct:
//
//	func (m *image) add(b []byte) { m.body = append(m.body, b...) }
//
// The model of append needs a slice that nothing else can append to, and the
// caller of add still has the old struct. So the new code appends to a copy. This
// is the same if m.body is the only name for its memory. The function then needs
// that from its callers, see needs, and says for which slices it still holds at
// its end, see keeps.

// slicePaths returns the paths of the slices in a struct, such as .in.buf.
func slicePaths(f form, prefix string, depth int) []string {
	if f.kind == stateForm {
		f = f.pointee()
	}
	s := structOf(f.t)
	if s == nil || f.kind != plainForm && f.kind != structForm || depth > 4 {
		return nil
	}
	var out []string
	for i := range s.NumFields() {
		field := f.field(i)
		path := prefix + "." + s.Field(i).Name()
		if _, ok := s.Field(i).Type().Underlying().(*types.Slice); ok && field.kind == plainForm {
			out = append(out, path)
		}
		out = append(out, slicePaths(field, path, depth+1)...)
	}
	return out
}

// owns reports whether the slice at p is the only name for its memory.
func (u *handedUnit) owns(p *handedPlace) bool {
	if !u.isAlone(p.text) {
		return false
	}
	u.require(p.text)
	return true
}

// ownLists finds the slices that a rule gets and may write to. Nobody looks at
// them when the rule is done, so their elements can be the rule's own. That is
// only right if no other input can lead to the same memory.
func ownLists(params *types.Tuple) map[int]bool {
	out := map[int]bool{}
	for i := range params.Len() {
		list, ok := params.At(i).Type().Underlying().(*types.Slice)
		if !ok {
			continue
		}
		elem := list.Elem()
		overlaps := func(t types.Type) bool {
			return holdsPart(t, elem) || holdsPart(elem, t) || holdsArray(t, elem) || holdsArray(elem, t)
		}
		shares := func(t types.Type) bool {
			return reachesType(t, func(t types.Type) bool {
				switch x := t.Underlying().(type) {
				case *types.Pointer:
					return overlaps(x.Elem())
				case *types.Slice:
					return overlaps(x.Elem())
				case *types.Interface, *types.Signature:
					return true // It can hold anything.
				}
				return false
			}, map[types.Type]bool{})
		}
		alone := !shares(elem)
		for j := range params.Len() {
			alone = alone && (j == i || !shares(params.At(j).Type()))
		}
		if alone {
			out[i] = true
		}
	}
	return out
}

// require notes that the function needs what it took for granted at its start.
func (u *handedUnit) require(text string) {
	if at, ok := u.granted[text]; ok {
		if u.out.needs == nil {
			u.out.needs = map[int]map[string]bool{}
		}
		if u.out.needs[at.param] == nil {
			u.out.needs[at.param] = map[string]bool{}
		}
		u.out.needs[at.param][at.path] = true
	}
}

// grant takes for granted that the slices in a parameter have no other name.
func (u *handedUnit) grant(s *handedSlot) {
	if s.form.kind != stateForm && s.form.kind != structForm {
		return
	}
	for _, path := range slicePaths(s.form, "", 0) {
		u.fresh[s.text+path] = true
		u.granted[s.text+path] = part{s.param, path}
	}
}

// kept returns the slices below the text at that have no other name now. Those
// that this holds for only if it did at the start are in given.
func (u *handedUnit) kept(at string) (all, given map[string]bool) {
	all, given = map[string]bool{}, map[string]bool{}
	for text, ok := range u.fresh {
		path, below := strings.CutPrefix(text, at+".")
		if !ok || !below || !u.isAlone(text) {
			continue
		}
		all["."+path] = true
		if _, granted := u.granted[text]; granted {
			given["."+path] = true
		}
	}
	return all, given
}

func intersect(a, b map[string]bool) map[string]bool {
	out := map[string]bool{}
	for k := range a {
		if b[k] {
			out[k] = true
		}
	}
	return out
}

// checkNeeds makes sure that the slices of an argument have no other name if the
// function needs it.
func (u *handedUnit) checkNeeds(needs map[string]bool, a *handedArg, pos token.Pos) {
	for path := range needs {
		ok := a.owned[path]
		if a.at != nil {
			if ok = u.isAlone(a.at.text + path); ok {
				u.require(a.at.text + path)
			}
		} else {
			for _, m := range a.moves {
				if rest, below := strings.CutPrefix(path, m.path); below {
					if ok = u.isAlone(m.slot.text + rest); ok {
						u.require(m.slot.text + rest)
					}
				}
			}
		}
		if !ok {
			u.fail(pos, "append in a call to a slice that something else can reach")
		}
	}
}

// afterCall says which slices of an argument have no other name after the call.
func (u *handedUnit) afterCall(f *handedFunc, i int, at string, had map[string]bool) {
	for text := range u.fresh {
		if strings.HasPrefix(text, at+".") {
			delete(u.fresh, text)
		}
	}
	for path := range f.keeps[i] {
		if !f.given[i][path] || had[path] {
			u.fresh[at+path] = true
		}
	}
	for path := range had {
		if !u.fresh[at+path] {
			u.killed(at + path)
		}
	}
}

// ownAppend writes x.f = append(x.f, ...) for a slice in a struct that came from
// somewhere else. It is false for any other assignment.
func (u *handedUnit) ownAppend(x *ast.AssignStmt) bool {
	if x.Tok != token.ASSIGN || len(x.Lhs) != 1 || len(x.Rhs) != 1 {
		return false
	}
	call, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr)
	if !ok || len(call.Args) == 0 {
		return false
	}
	id, ok := ast.Unparen(call.Fun).(*ast.Ident)
	if !ok {
		return false
	}
	if b, ok := u.src.info.Uses[id].(*types.Builtin); !ok || b.Name() != "append" {
		return false
	}
	to, from := u.placeOf(x.Lhs[0]), u.placeOf(call.Args[0])
	if to == nil || from == nil || to.text != from.text || to.text == to.slot.text || to.form.kind != plainForm {
		return false
	}
	root := to.slot.root()
	if root.param < 0 && !root.handed || root.gone || root.form.kind != stateForm && root.form.kind != structForm {
		return false
	}
	if !u.owns(to) {
		u.fail(x.Pos(), "append to a slice that something else can reach")
	}
	v := u.builtin(call, "append")[0]
	list := u.h.text(to.form)
	text, ok := strings.CutPrefix(v.text, "append("+to.text)
	if !ok {
		return false
	}
	u.accesses = nil
	u.line("%s = append(append(%s(nil), %s...)%s", to.text, list, to.text, text)
	u.change(to, to.through, x.Pos())
	u.fresh[to.text] = true
	return true
}

func pathsAt(fresh map[string]bool, at string) map[string]bool {
	out := map[string]bool{}
	for text, ok := range fresh {
		if path, below := strings.CutPrefix(text, at+"."); ok && below {
			out["."+path] = true
		}
	}
	return out
}

// give notes the slices without another name in a struct that is now at text.
func (u *handedUnit) give(text string, owned map[string]bool) {
	for path := range owned {
		u.fresh[text+path] = true
	}
}

func clonePaths(m map[string]bool, prefix string, into map[string]bool) {
	for path := range maps.Keys(m) {
		into[prefix+path] = true
	}
}

// renew runs do, which gives the variable or field at text a new value. A slice
// there that had no other name before and has none after is no loss for a loop.
func (u *handedUnit) renew(text string, do func()) {
	below := func(t string) bool { return t == text || strings.HasPrefix(t, text+".") }
	before := maps.Clone(u.fresh)
	lost := make([]map[string]bool, len(u.loops))
	for i, l := range u.loops {
		lost[i] = maps.Clone(l.killed)
	}
	do()
	for t := range before {
		if !below(t) || !u.fresh[t] {
			continue
		}
		for i, l := range u.loops {
			if !lost[i][t] {
				delete(l.killed, t)
			}
		}
	}
}
