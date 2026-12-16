package core

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/ssa"
)

// A fresh Boolean-keyed map has at most two entries. Try both permutations
// of the domain, skipping absent keys. This extra input belongs only to the
// root model: a Go caller cannot supply an order to a callee.
func (l *lowering) stableRange(env bindings, m *ssa.MakeMap, it *ssa.Range) (*Program, error) {
	mt := m.Type().Underlying().(*types.Map)
	if l.typ(mt.Key()) != "bool" || l.typ(mt.Elem()) != "uint8" {
		return nil, l.fail(it, "expected a local map[bool]uint8")
	}
	// Check stability even on paths skipped by every order (empty map).
	initialized := false
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.MakeMap:
				if v != m {
					return nil, l.fail(v, "expected one local map")
				}
			case *ssa.MapUpdate:
				if initialized || b != it.Block() || v.Map != m {
					return nil, l.fail(v, "mutation during map iteration")
				}
			case *ssa.Range:
				if v != it {
					return nil, l.fail(v, "expected one range")
				}
				initialized = true
			case *ssa.Next, *ssa.Extract, *ssa.Phi, *ssa.If, *ssa.Jump, *ssa.Return, *ssa.BinOp:
			default:
				return nil, l.fail(inst, "unsupported stable range operation")
			}
		}
	}
	p := l.p
	l.initLocations()
	order := &Expr{Op: "arg", Type: "bool", ID: len(p.Inputs)}
	p.Inputs = append(p.Inputs, "bool")
	p.MapOrder = true
	p.Version = wireVersion(valueIR | mapOrderWitness)
	var err error
	p.Entry, err = walkBranch(&Node{}, order, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
		return l.rangePath(path, it, edge == 0)
	})
	if err != nil {
		return nil, err
	}
	return p, nil
}

// Follow the actual Next/Extract edges and simultaneous phi assignments.
// Only constant keys, total byte additions and resolved branches are admitted.
func (l *lowering) rangePath(env bindings, it *ssa.Range, first bool) (*Node, error) {
	read := l.operands(env)
	entries := map[bool]*Expr{}
	keys := []bool{first, !first}
	var tuple [3]*Expr
	var next *ssa.Next
	var from *ssa.BasicBlock
	b := it.Block()
	for {
		if !l.work.charge(len(b.Instrs), maxMapWork) {
			return nil, l.fail(it, "map range expansion limit")
		}
		start, err := l.bindPhis(from, b, env)
		if err != nil {
			return nil, err
		}
		from = b
		for _, inst := range b.Instrs[start:] {
			switch v := inst.(type) {
			case *ssa.MakeMap, *ssa.Range:
			case *ssa.MapUpdate:
				k, ok := v.Key.(*ssa.Const)
				if !ok || read(v.Value) == nil {
					return nil, l.fail(v, "expected a constant Boolean key and scalar value")
				}
				entries[constant.BoolVal(k.Value)] = read(v.Value)
			case *ssa.Next:
				if v.Iter != it || next != nil && next != v {
					return nil, l.fail(v, "unsupported map iterator")
				}
				next = v
				tuple = [3]*Expr{boolLiteral(false)}
				for len(keys) > 0 {
					k := keys[0]
					keys = keys[1:]
					if val := entries[k]; val != nil {
						tuple = [3]*Expr{boolLiteral(true), boolLiteral(k), val}
						break
					}
				}
			case *ssa.Extract:
				if next == nil || v.Tuple != next {
					return nil, l.fail(v, "unsupported range tuple")
				}
				env[v] = tuple[v.Index]
			case *ssa.BinOp:
				e := l.binary(v, read)
				if e == nil || v.Op != token.ADD || e.Type != "uint8" {
					return nil, l.fail(v, "expected byte addition")
				}
				env[v] = e
			case *ssa.Jump:
				b = from.Succs[0]
			case *ssa.If:
				c := read(v.Cond)
				if c == nil || c.Op != "const" || c.Type != "bool" {
					return nil, l.fail(v, "unresolved range branch")
				}
				b = from.Succs[1]
				if c.Value == "true" {
					b = from.Succs[0]
				}
			case *ssa.Return:
				e := read(v.Results[0])
				if e == nil {
					return nil, l.fail(v, "unresolved range result")
				}
				n := &Node{Kind: "return", Values: []*Expr{e}}
				l.p.locations.exits[n] = l.site(v)
				return n, nil
			default:
				return nil, l.fail(inst, "unsupported range operation")
			}
		}
	}
}

func (p *Program) validMapOrder() bool {
	last := len(p.Inputs) - 1
	return len(p.Callees) == 0 &&
		last >= 0 && p.Inputs[last] == "bool" && scalarTypes(p.Inputs) &&
		len(p.Results) == 1 && scalarTypes(p.Results) &&
		p.Entry != nil && p.Entry.Kind == "branch" && p.Entry.Cond != nil &&
		p.Entry.Cond.Op == "arg" && p.Entry.Cond.ID == last
}
