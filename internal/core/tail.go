package core

import (
	"fmt"
	"go/types"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// tailTarget recognizes a single local successor, possibly called at
// multiple sites. Require a separate base return and no pending work.
func tailTarget(f *ssa.Function) *ssa.Function {
	var target *ssa.Function
	base := false
blocks:
	for _, b := range f.Blocks {
		for i, inst := range b.Instrs {
			switch c := inst.(type) {
			case *ssa.Return:
				base = true
			case *ssa.Call:
				if _, ok := c.Call.Value.(*ssa.Builtin); ok {
					continue
				}
				g := c.Call.StaticCallee()
				if g == nil || g.Pkg != f.Pkg || g.Parent() != nil || g.Synthetic != "" || g.Signature.Recv() != nil ||
					!types.Identical(f.Signature, g.Signature) || target != nil && target != g || i+2 != len(b.Instrs) {
					return nil
				}
				r, ok := b.Instrs[i+1].(*ssa.Return)
				if !ok || len(r.Results) != 1 || r.Results[0] != c {
					return nil
				}
				target = g
				continue blocks
			}
		}
	}
	if !base {
		return nil
	}
	return target
}

// A call replaces all scalar slots simultaneously. A leading read-only
// slice stays in the argument environment throughout the recursion.
func (l *lowering) tailLoop(target *ssa.Function) (*Program, error) {
	p := l.p
	root := l.f
	l.tailRoot = root
	p.Version = wireVersion(explicitFuel)
	p.Entry = &Node{Kind: "next"}
	p.locations.exits[p.Entry] = p.locations.function
	for i, t := range p.Inputs {
		if i == 0 && isSlice(t) {
			continue
		}
		p.Slots = append(p.Slots, t)
		p.Entry.Values = append(p.Entry.Values, &Expr{Op: "arg", ID: i, Type: t})
	}
	if root != target {
		p.Slots = append(p.Slots, "bool")
		p.Entry.Values = append(p.Entry.Values, tailTag(false))
	}
	body := func(f *ssa.Function) (*Node, error) {
		l.f = f
		l.seen = map[*ssa.BasicBlock]bool{}
		env := bindings{}
		slot := 0
		for i, param := range f.Params {
			t := p.Inputs[i]
			if i == 0 && isSlice(t) {
				env[param] = &Expr{Op: "arg", Type: t}
				continue
			}
			env[param] = &Expr{Op: "slot", ID: slot, Type: t}
			slot++
		}
		n, err := l.walk(nil, f.Blocks[0], env, nil)
		if err == nil && len(l.seen) != len(f.Blocks) {
			return nil, fmt.Errorf("%s: disconnected blocks", f)
		}
		return n, err
	}
	first, err := body(root)
	if err != nil {
		return nil, err
	}
	p.Step = first
	if root != target {
		second, err := body(target)
		if err != nil {
			return nil, err
		}
		p.Step = &Node{Kind: "branch", Cond: &Expr{Op: "slot", ID: len(p.Slots) - 1, Type: "bool"}, Yes: second, No: first}
	}
	p.numberSites()
	return p, nil
}

func tailTag(second bool) *Expr {
	return &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(second)}
}

func (l *lowering) tailNext(c *ssa.Call, env bindings, checks []*Expr) (*Node, error) {
	n := &Node{Kind: "next", Checks: checks}
	l.p.locations.exits[n] = l.site(c)
	for i, arg := range c.Call.Args {
		if i == 0 && isSlice(l.p.Inputs[i]) {
			if arg != l.f.Params[0] {
				return nil, l.fail(c, "recursive call changes slice")
			}
			continue
		}
		e := l.value(env, arg)
		if e == nil {
			return nil, l.fail(c, "unsupported recursive argument")
		}
		if e = l.withNil(env, arg, e, l.p.Inputs[i]); e == nil {
			return nil, l.fail(c, nilUnknown)
		}
		n.Values = append(n.Values, e)
	}
	if target := c.Call.StaticCallee(); target != l.f {
		n.Values = append(n.Values, tailTag(target != l.tailRoot))
	}
	return n, nil
}
