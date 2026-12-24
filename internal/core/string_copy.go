package core

import (
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// strings.Clone copies a string into new memory and makes a string of that
// memory without a second copy:
//
//	b := make([]byte, len(s))
//	copy(b, s)
//	return unsafe.String(&b[0], len(b))
//
// Nothing else reaches b, so b holds the bytes of s from the copy on, and the
// result has the same bytes. The check of the index 0 stays in the model.

// stringCopy names the instructions of one such copy.
type stringCopy struct {
	from  ssa.Value // the string
	first *ssa.IndexAddr
	size  *ssa.Call // len(b)
	made  *ssa.Call // unsafe.String
	skip  map[ssa.Instruction]bool
}

func builtinCall(v any, name string) *ssa.Call {
	c, ok := v.(*ssa.Call)
	if !ok {
		return nil
	}
	if b, ok := c.Call.Value.(*ssa.Builtin); !ok || b.Name() != name {
		return nil
	}
	return c
}

// findStringCopy returns the copy that starts with m, or nil.
func findStringCopy(m *ssa.MakeSlice) *stringCopy {
	size := builtinCall(m.Len, "len")
	if size == nil || m.Cap != m.Len || !types.Identical(m.Type(), types.NewSlice(types.Typ[types.Byte])) {
		return nil
	}
	s := size.Call.Args[0]
	if !types.Identical(types.Default(s.Type()), types.Typ[types.String]) {
		return nil
	}
	out := &stringCopy{from: s, skip: map[ssa.Instruction]bool{m: true}}
	var filled *ssa.Call
	for _, ref := range *m.Referrers() {
		if c := builtinCall(ref, "copy"); c != nil && filled == nil && c.Call.Args[0] == m && c.Call.Args[1] == s && len(*c.Referrers()) == 0 {
			filled = c
			continue
		}
		if c := builtinCall(ref, "len"); c != nil && out.size == nil {
			out.size = c
			continue
		}
		at, ok := ref.(*ssa.IndexAddr)
		if !ok || out.first != nil || !intLiteral(at.Index, 0) || len(*at.Referrers()) != 1 {
			return nil
		}
		out.first = at
	}
	if filled == nil || out.first == nil || out.size == nil {
		return nil
	}
	out.made = builtinCall((*out.first.Referrers())[0], "String")
	if out.made == nil || out.made.Call.Args[0] != out.first || out.made.Call.Args[1] != out.size {
		return nil
	}
	// The copy comes first, and the string is made in the same run through b.
	position := map[ssa.Instruction]int{}
	for i, inst := range m.Block().Instrs {
		position[inst] = i + 1
	}
	last := 0
	for _, inst := range []ssa.Instruction{m, filled, out.first, out.made} {
		if position[inst] <= last {
			return nil
		}
		last = position[inst]
	}
	out.skip[filled] = true
	return out
}

// copiesString lowers an instruction of a string copy. The check, if any, is
// the one that inst makes.
func (l *lowering) copiesString(env bindings, inst ssa.Instruction) (check *Expr, handled bool) {
	if l.p.Writable || l.p.hasMemory() {
		return nil, false
	}
	if m, ok := inst.(*ssa.MakeSlice); ok {
		if c := findStringCopy(m); c != nil {
			if l.copies == nil {
				l.copies = map[ssa.Instruction]*stringCopy{}
			}
			for part := range c.skip {
				l.copies[part] = c
			}
			l.copies[c.first], l.copies[c.size], l.copies[c.made] = c, c, c
		}
	}
	c := l.copies[inst]
	if c == nil {
		return nil, false
	}
	s := l.value(env, c.from)
	if s == nil || s.Type != "string" {
		return nil, false
	}
	switch {
	case inst == c.first:
		return indexedRead(s, &Expr{Op: "const", Type: "int", Value: "0"}), true
	case inst == c.size:
		env[c.size] = &Expr{Op: "len", Type: "int", Args: []*Expr{s}}
	case inst == c.made:
		bytes := &Expr{Op: "byte-copy", Type: "[]uint8", Args: []*Expr{s}}
		env[c.made] = &Expr{Op: "byte-copy", Type: "string", Args: []*Expr{bytes}}
	}
	return nil, true
}
