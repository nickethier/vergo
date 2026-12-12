package core

import (
	"fmt"
	"maps"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// Each header is a cut point in the SSA graph. A transition evaluates
// all incoming values before updating the tag, integer slots and memory.
type loopPhase struct {
	header  *ssa.BasicBlock
	phis    []*ssa.Phi
	entered bool
	slots   []ssa.Value
	tag     int
}

type loopPlan struct {
	phases             []loopPhase
	tagBits, registers int
}

func (p *loopPlan) at(b *ssa.BasicBlock) *loopPhase {
	for i := range p.phases {
		if p.phases[i].header == b {
			return &p.phases[i]
		}
	}
	return nil
}

func (l *lowering) naturalLoop(h *ssa.BasicBlock, maxPhis int) (loopPhase, map[*ssa.BasicBlock]bool, error) {
	loop := loopPhase{header: h}
	var pending []*ssa.BasicBlock
	hasPreheader := false
	for _, b := range h.Preds {
		if h.Dominates(b) {
			pending = append(pending, b)
		} else {
			hasPreheader = true
		}
	}
	if !hasPreheader {
		return loop, nil, l.fail(h.Instrs[0], "missing preheader")
	}
	blocks := map[*ssa.BasicBlock]bool{h: true}
	for len(pending) > 0 {
		last := len(pending) - 1
		b := pending[last]
		pending = pending[:last]
		if blocks[b] {
			continue
		}
		if !h.Dominates(b) {
			return loop, nil, l.fail(b.Instrs[0], "loop has an alternate entry")
		}
		blocks[b] = true
		pending = append(pending, b.Preds...)
	}
	for _, inst := range h.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		if len(loop.phis) == maxPhis || l.typ(phi.Type()) != "int" {
			return loop, nil, l.fail(phi, "unsupported nested loop phi")
		}
		loop.phis = append(loop.phis, phi)
	}
	if len(loop.phis) == 0 {
		return loop, nil, l.fail(h.Instrs[0], "missing nested loop phi")
	}
	return loop, blocks, nil
}

// Keep the tag encodings used by existing proof modules. The allocator
// and transition builder below are independent of the loop topology.
func (l *lowering) planLoops(headers []*ssa.BasicBlock) error {
	blocks := l.f.DomPreorder()
	p := &loopPlan{tagBits: len(headers) / 2, registers: 2}
	var regions []map[*ssa.BasicBlock]bool
	for _, b := range blocks {
		if !slices.Contains(headers, b) {
			continue
		}
		phase, region, err := l.naturalLoop(b, 3)
		if err != nil {
			return err
		}
		phase.tag = len(p.phases)
		p.phases = append(p.phases, phase)
		regions = append(regions, region)
	}
	if len(p.phases) != len(headers) {
		return l.fail(headers[0].Instrs[0], "unreachable loop phase")
	}
	enclosed := true
	for _, phase := range p.phases[1:] {
		if !regions[0][phase.header] {
			enclosed = false
		}
	}
	switch {
	case len(headers) == 2:
		if !p.phases[0].header.Dominates(p.phases[1].header) {
			return l.fail(headers[0].Instrs[0], "writable loops must be nested or sequential")
		}
	case enclosed:
		p.registers = 3
	default:
		// Two sequential scans followed by a nested pair. For this
		// layout the two bits mean inner and initial, respectively.
		for i, phase := range p.phases {
			for j, later := range p.phases[i+1:] {
				if !phase.header.Dominates(later.header) || regions[i][later.header] != (i == 2 && j == 0) {
					return l.fail(later.header.Instrs[0], "unsupported loop hierarchy")
				}
			}
			p.phases[i].tag = [4]int{1, 3, 0, 2}[i]
		}
	}
	for i := range p.phases {
		p.phases[i].slots = make([]ssa.Value, p.registers)
	}
	if err := l.allocateSlots(p, blocks); err != nil {
		return err
	}
	l.header, l.loops = p.phases[0].header, p
	for range p.tagBits {
		l.p.Slots = append(l.p.Slots, "bool")
	}
	for range p.registers {
		l.p.Slots = append(l.p.Slots, "int")
	}
	l.p.Slots = append(l.p.Slots, "[]uint64")
	return nil
}

// The liveness at a block starts after its phis, whose operands are read
// on predecessor edges. Arguments and constants need no state slots.
func liveAfterPhis(blocks []*ssa.BasicBlock) map[*ssa.BasicBlock]map[ssa.Value]bool {
	live := make(map[*ssa.BasicBlock]map[ssa.Value]bool, len(blocks))
	add := func(set map[ssa.Value]bool, v ssa.Value) {
		if _, ok := v.(ssa.Instruction); ok {
			set[v] = true
		}
	}
	var operands []*ssa.Value
	for changed := true; changed; {
		changed = false
		for _, b := range slices.Backward(blocks) {
			set := make(map[ssa.Value]bool)
			for _, s := range b.Succs {
				for v := range live[s] {
					if phi, ok := v.(*ssa.Phi); !ok || phi.Block() != s {
						set[v] = true
					}
				}
				pred := slices.Index(s.Preds, b)
				for _, inst := range s.Instrs {
					phi, ok := inst.(*ssa.Phi)
					if !ok {
						break
					}
					add(set, phi.Edges[pred])
				}
			}
			for _, inst := range slices.Backward(b.Instrs) {
				if _, ok := inst.(*ssa.Phi); ok {
					break
				}
				if v, ok := inst.(ssa.Value); ok {
					delete(set, v)
				}
				for _, operand := range inst.Operands(operands[:0]) {
					add(set, *operand)
				}
			}
			if !maps.Equal(set, live[b]) {
				live[b] = set
				changed = true
			}
		}
	}
	return live
}

func (l *lowering) allocateSlots(loops *loopPlan, blocks []*ssa.BasicBlock) error {
	live := liveAfterPhis(blocks)
	// Prefer header phis in dominance order, then values defined between
	// headers. Interference depends only on values carried together.
	needed := make(map[ssa.Value]bool)
	var values []ssa.Value
	for i := range loops.phases {
		loop := &loops.phases[i]
		set := live[loop.header]
		if set == nil {
			set = make(map[ssa.Value]bool)
			live[loop.header] = set
		}
		for _, phi := range loop.phis {
			values = append(values, phi)
			set[phi] = true
		}
		if len(set) > loops.registers {
			return l.fail(loop.phis[0], "too many live values at loop header")
		}
		maps.Copy(needed, set)
	}
	for _, v := range values {
		delete(needed, v)
	}
	for _, b := range blocks {
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok && needed[v] {
				values = append(values, v)
			}
		}
	}
	assigned := make(map[ssa.Value]int, len(values))
	for _, v := range values {
		inst := v.(ssa.Instruction)
		if l.typ(v.Type()) != "int" {
			return l.fail(inst, "unsupported live value at loop header")
		}
		occupied := make([]bool, loops.registers)
		for _, loop := range loops.phases {
			if live[loop.header][v] {
				for i, w := range loop.slots {
					occupied[i] = occupied[i] || w != nil
				}
			}
		}
		slot := slices.Index(occupied, false)
		if phi, ok := v.(*ssa.Phi); ok {
			for _, incoming := range phi.Edges {
				if i, ok := assigned[incoming]; ok && !occupied[i] {
					slot = i
					break
				}
			}
		}
		if slot < 0 {
			return l.fail(inst, "cannot assign live loop slots")
		}
		assigned[v] = slot
		for i := range loops.phases {
			loop := &loops.phases[i]
			if live[loop.header][v] {
				loop.slots[slot] = v
			}
		}
	}
	return nil
}

func (l *lowering) loopStep(args bindings) (*Node, error) {
	args[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: l.loops.tagBits + l.loops.registers}
	trees := make([]*Node, len(l.loops.phases))
	for i := range l.loops.phases {
		loop := &l.loops.phases[i]
		env := maps.Clone(args)
		for j, v := range loop.slots {
			if v != nil {
				env[v] = &Expr{Op: "slot", Type: "int", ID: l.loops.tagBits + j}
			}
		}
		tree, err := l.walk(nil, loop.header, env, nil)
		if err != nil {
			return nil, err
		}
		trees[loop.tag] = tree
	}
	for _, loop := range l.loops.phases {
		if !loop.entered {
			return nil, fmt.Errorf("%s: unreachable loop phase", l.f)
		}
	}
	var selectTag func([]*Node, int) *Node
	selectTag = func(nodes []*Node, bit int) *Node {
		if len(nodes) == 1 {
			return nodes[0]
		}
		half := len(nodes) / 2
		return &Node{Kind: "branch", Cond: &Expr{Op: "slot", Type: "bool", ID: bit},
			Yes: selectTag(nodes[half:], bit+1), No: selectTag(nodes[:half], bit+1)}
	}
	return selectTag(trees, 0), nil
}

func (l *lowering) loopNext(from *ssa.BasicBlock, loop *loopPhase, env bindings, checks []*Expr) (*Node, error) {
	pred := slices.Index(loop.header.Preds, from)
	if pred < 0 {
		return nil, l.fail(loop.phis[0], "missing predecessor")
	}
	if !loop.header.Dominates(from) {
		loop.entered = true
	}
	n := &Node{Kind: "next", Checks: checks}
	for bit := l.loops.tagBits - 1; bit >= 0; bit-- {
		n.Values = append(n.Values, &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(loop.tag&(1<<bit) != 0)})
	}
	for _, v := range loop.slots {
		if v == nil {
			n.Values = append(n.Values, &Expr{Op: "const", Type: "int", Value: "0"})
			continue
		}
		incoming := v
		if phi, ok := v.(*ssa.Phi); ok && phi.Block() == loop.header {
			incoming = phi.Edges[pred]
		}
		value := l.value(env, incoming)
		if value == nil {
			return nil, l.fail(v.(ssa.Instruction), "unresolved incoming loop value")
		}
		n.Values = append(n.Values, value)
	}
	n.Values = append(n.Values, env[nil])
	l.p.locations.exits[n] = l.site(loop.phis[0])
	return n, nil
}
