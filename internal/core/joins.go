package core

import (
	"fmt"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// A Block is a shared continuation within a function. A jump binds every
// parameter simultaneously. Function arguments remain in scope. Loop slots
// and parameters of the previous block must cross the edge explicitly.
// Targets are one-based in reverse topological order. Only next can cycle.
type Block struct {
	Params []string
	Body   *Node
}

type join struct {
	live   []ssa.Value
	target int
}

// Share scalar continuations. Mutable memory and calls still need their
// own state threaded through edges. Keep those on their existing ABIs.
func (l *lowering) planJoins() error {
	p := l.p
	if len(l.graph.active) != 1 || !scalarTypes(p.Inputs) || !scalarTypes(p.Results) || l.borrow != nil || l.callback != nil || l.header != nil && l.loops == nil {
		return nil
	}
	var targets []*ssa.BasicBlock
	for _, b := range l.f.Blocks {
		if len(b.Preds) > 1 && (l.loops == nil || l.loops.at(b) == nil) {
			targets = append(targets, b)
		}
		for _, i := range b.Instrs {
			switch i.(type) {
			case *ssa.Phi, *ssa.BinOp, *ssa.UnOp, *ssa.Convert, *ssa.ChangeType, *ssa.If, *ssa.Jump, *ssa.Return:
			default:
				return nil
			}
		}
	}
	if len(targets) == 0 {
		return nil
	}
	blocks := l.f.DomPreorder()
	live, err := l.liveAfterPhis(blocks)
	if err != nil {
		return err
	}
	// Match the loop planner's post-phi liveness. Order live-ins by their
	// defining instruction rather than map iteration or predecessor order.
	order := map[ssa.Value]int{}
	for _, b := range blocks {
		for _, i := range b.Instrs {
			if v, ok := i.(ssa.Value); ok {
				order[v] = len(order)
			}
		}
	}
	joins := make(map[*ssa.BasicBlock]*join, len(targets))
	for _, b := range targets {
		j := new(join)
		for v := range live[b] {
			if !scalarType(l.typ(v.Type())) {
				return nil
			}
			j.live = append(j.live, v)
		}
		slices.SortFunc(j.live, func(a, b ssa.Value) int { return order[a] - order[b] })
		joins[b] = j
	}
	l.joins = joins
	return nil
}

// Bind phi operands on the incoming edge. Lower each suffix once with a
// fresh environment, so expressions from the first path cannot leak in.
func (l *lowering) jump(from, b *ssa.BasicBlock, j *join, env bindings, checks []*Expr) (*Node, error) {
	if l.active[b] {
		return nil, l.fail(b.Instrs[0], "cycle outside loop header")
	}
	start, err := l.bindPhis(from, b, env)
	if err != nil {
		return nil, err
	}
	if !l.work.charge(1+len(j.live), maxIRSize) {
		return nil, l.fail(b.Instrs[0], "excessive edge arguments").because(errLimit)
	}
	edge := &Node{Kind: "jump", Checks: checks}
	for _, v := range j.live {
		e := l.value(env, v)
		if e == nil {
			return nil, l.fail(b.Instrs[0], "unresolved block argument")
		}
		edge.Values = append(edge.Values, e)
	}
	if j.target == 0 {
		if !l.work.charge(len(b.Instrs), maxIRSize) || len(l.active) > 512 {
			return nil, l.fail(b.Instrs[0], "excessive block expansion").because(errLimit)
		}
		l.active[b], l.seen[b] = true, true
		defer delete(l.active, b)
		local := bindings{}
		for _, param := range l.f.Params {
			local[param] = env[param]
		}
		var block Block
		for k, v := range j.live {
			t := l.typ(v.Type())
			block.Params = append(block.Params, t)
			local[v] = &Expr{Op: "param", Type: t, ID: k}
		}
		block.Body, err = l.walkTail(b, start, local, nil, nil)
		if err != nil {
			return nil, err
		}
		l.p.Blocks = append(l.p.Blocks, block)
		j.target = len(l.p.Blocks)
	}
	edge.Target = j.target
	l.p.locations.exits[edge] = l.site(from.Instrs[len(from.Instrs)-1])
	return edge, nil
}

// Check each continuation once. All incoming expressions must be checked
// before the jump. Only their typed values survive, never the check cache.
func (b *bodyValidator) blocks() error {
	b.used = make([]bool, len(b.p.Blocks))
	for i, block := range b.p.Blocks {
		if err := b.charge(1+len(block.Params), 0); err != nil {
			return err
		}
		if !scalarTypes(block.Params) {
			return fmt.Errorf("invalid block %d signature", i+1)
		}
		b.enters = false
		b.params = block.Params
		if err := b.node(block.Body, 0); err != nil {
			return fmt.Errorf("block %d: %w", i+1, err)
		}
		b.reachesNext = append(b.reachesNext, b.enters)
		if err := make(checkedExpressions).path(block.Body, requiresCheck); err != nil {
			return fmt.Errorf("block %d: %w", i+1, err)
		}
	}
	b.enters = false
	b.params = nil
	return nil
}
