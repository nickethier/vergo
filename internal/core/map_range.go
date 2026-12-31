package core

import (
	"errors"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A range loop over a map input goes over the keys in the order of the list
// that models the map. Go picks the order anew for every loop, so this is only
// right if a run enters at most one loop over each input: the list can then be
// in the order of that loop, and a proof covers every list. Two loops, or two
// calls of a function with a loop, could see different orders, so the loader
// rejects them. A map that the function builds is a list in the order of its
// writes, which is just one of the orders, so it cannot be ranged over either.

const (
	MapRangeAssumptionKey = "map_range"
	MapRangeAssumption    = "A range loop over a map visits the keys in the order of the list in the model. Go can choose any order for each loop. A theorem about every list covers every order. One that uses the function twice with the same list does not cover two calls in Go, which can visit the keys in different orders."

	rangeTwice    = "map that a run can range over more than once, in an order that Go can change"
	rangeOther    = "range over a map that is not a parameter of the function"
	rangeInCallee = "call of a function value or method that ranges over a map"
)

// A range in a callee needs the copy that shares captured variables.
// A range in the function itself can also use the simpler copy.
var (
	errMapRange    = errors.New("map range needs an independent order")
	errCalleeRange = errors.New("map range in a callee")
)

// visit records that an instruction ranges over each of ms. One call can range
// over the same map twice, as two of its arguments.
func (l *lowering) visit(at ssa.Instruction, ms ...ssa.Value) error {
	var params []*ssa.Parameter
	for _, m := range ms {
		if named, ok := m.(*ssa.ChangeType); ok {
			m = named.X
		}
		if nilConstant(m) {
			continue // There is only one order of no entries.
		}
		param, ok := m.(*ssa.Parameter)
		if !ok || l.visits == nil || !slices.Contains(l.f.Params, param) {
			return l.fail(at, rangeOther).because(errMapRange)
		}
		params = append(params, param)
	}
	if params != nil {
		l.visits[at] = params
	}
	return nil
}

// visitCall records the arguments that a callee ranges over.
func (l *lowering) visitCall(c *ssa.Call, callee *Program) error {
	var ms []ssa.Value
	for _, i := range callee.MapVisits {
		if c.Call.IsInvoke() || i >= len(c.Call.Args) {
			return l.fail(c, rangeInCallee).because(errCalleeRange)
		}
		if x, ok := c.Call.Args[i].(*ssa.Const); ok && x.IsNil() {
			continue // There is only one order of no entries.
		}
		ms = append(ms, c.Call.Args[i])
	}
	if ms == nil {
		return nil
	}
	return l.visit(c, ms...)
}

// rangeOver returns a range loop over the map m, which names what is unsupported
// better than the value that the loop would keep.
func rangeOver(m ssa.Value) ssa.Instruction {
	for _, ref := range *m.Referrers() {
		at, ok := ref.(*ssa.Range)
		if !ok {
			continue
		}
		if _, isMap := at.X.Type().Underlying().(*types.Map); isMap {
			return at
		}
	}
	return nil
}

// checkMapVisits rejects a function that can range over an input twice, and
// lists the inputs that it ranges over.
func (l *lowering) checkMapVisits() error {
	if len(l.visits) == 0 {
		return nil
	}
	for _, b := range l.f.Blocks { // in source order, for a stable message
		for i, at := range b.Instrs {
			ms := l.visits[at]
			if len(ms) == 0 {
				continue
			}
			for j, m := range ms {
				if slices.Contains(ms[:j], m) {
					return l.fail(at, rangeTwice).because(errMapRange)
				}
				if again := l.visitAfter(b, i, m); again != nil {
					return l.fail(again, rangeTwice).because(errMapRange)
				}
				if id := slices.Index(l.f.Params, m); !slices.Contains(l.p.MapVisits, id) {
					l.p.MapVisits = append(l.p.MapVisits, id)
				}
			}
		}
	}
	slices.Sort(l.p.MapVisits)
	return nil
}

// visitAfter finds a range over m that can run after instruction i of b, which
// is the same one if b is in a loop.
func (l *lowering) visitAfter(b *ssa.BasicBlock, i int, m *ssa.Parameter) ssa.Instruction {
	in := func(list []ssa.Instruction) ssa.Instruction {
		for _, at := range list {
			if slices.Contains(l.visits[at], m) {
				return at
			}
		}
		return nil
	}
	if at := in(b.Instrs[i+1:]); at != nil {
		return at
	}
	seen := map[*ssa.BasicBlock]bool{}
	for pending := slices.Clone(b.Succs); len(pending) != 0; {
		next := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		if seen[next] {
			continue
		}
		seen[next] = true
		if at := in(next.Instrs); at != nil {
			return at
		}
		pending = append(pending, next.Succs...)
	}
	return nil
}

// passes reports whether an edge into header starts the next pass of the loop
// of it, rather than another loop inside or around that one.
func passes(it *ssa.Range, header, from *ssa.BasicBlock) bool {
	return header.Dominates(from) && slices.ContainsFunc(*it.Referrers(), func(use ssa.Instruction) bool {
		_, next := use.(*ssa.Next)
		return next && use.Block() == header
	})
}

// nextEntry binds the results of one step of a range loop over m. The iterator
// is the number of keys that the loop has passed. See passes for its increment.
func (l *lowering) nextEntry(env bindings, v *ssa.Next, m *Expr) {
	key, elem, _ := mapType(m.Type)
	i := env[v.Iter]
	k := &Expr{Op: "map-key", Type: key, Args: []*Expr{m, i}}
	parts := []*Expr{
		{Op: "<", Type: "bool", Args: []*Expr{i, {Op: "len", Type: "int", Args: []*Expr{m}}}},
		k,
		{Op: "map-get", Type: elem, Args: []*Expr{m, k}},
	}
	if m.Op == "const" && m.Value == "[]" {
		parts[0] = boolLiteral(false)
	}
	for _, use := range *v.Referrers() {
		if x, ok := use.(*ssa.Extract); ok {
			env[x] = parts[x.Index]
		}
	}
	env[v] = parts[0]
}

// mapKeys returns the keys of a map in the order of its list, without entries
// that an earlier one hides.
func mapKeys(m Value) []Value {
	var keys []Value
	for _, entry := range m.Fields {
		if k := entry.Fields[0]; !slices.ContainsFunc(keys, func(other Value) bool { return equalValue(k, other) }) {
			keys = append(keys, k)
		}
	}
	return keys
}

// rangesOver reports whether a range loop goes over a map that is a parameter.
func rangesOver(v *ssa.Range) bool {
	_, param := v.X.(*ssa.Parameter)
	_, m := v.X.Type().Underlying().(*types.Map)
	return param && m
}
