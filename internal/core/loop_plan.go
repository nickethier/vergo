package core

import (
	"fmt"
	"go/types"
	"maps"
	"math/bits"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// Each header is a cut point in the SSA graph. A transition evaluates
// all incoming values before updating the tag, typed slots and optional memory.
type loopPhase struct {
	header  *ssa.BasicBlock
	phis    []*ssa.Phi
	entered bool
	slots   []ssa.Value
	// elements are addresses that the loop follows, see followedElement.
	elements []*ssa.IndexAddr
	tag      int
}

type loopPlan struct {
	phases    []loopPhase
	tagBits   int
	registers []string
	general   bool // the layout of generalWindow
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
		if maxPhis > 0 && (len(loop.phis) == maxPhis || l.typ(phi.Type()) != "int") {
			return loop, nil, l.fail(phi, "unsupported nested loop phi")
		}
		loop.phis = append(loop.phis, phi)
	}
	if maxPhis > 0 && len(loop.phis) == 0 {
		return loop, nil, l.fail(h.Instrs[0], "missing nested loop phi")
	}
	return loop, blocks, nil
}

// Keep the tag encodings used by existing proof modules. The allocator
// and transition builder below are independent of the loop topology.
func (l *lowering) planLoops(headers []*ssa.BasicBlock) error {
	return l.planPhases(headers, false)
}

// planWindowLoops plans several loops in a function that writes its slice. Two
// and four loops keep the layouts that proof modules use, with their limits, so
// no model of theirs can change. Other numbers get a layout that has no limit on
// how the loops follow or contain each other, because each transition names the
// next header.
func (l *lowering) planWindowLoops(headers []*ssa.BasicBlock) error {
	if len(headers) > maxWindowLoops {
		return l.fail(headers[maxWindowLoops].Instrs[0], "multiple loop headers")
	}
	return l.planPhases(headers, len(headers) != 2 && len(headers) != 4)
}

func (l *lowering) planPhases(headers []*ssa.BasicBlock, general bool) error {
	blocks := l.f.DomPreorder()
	p := &loopPlan{tagBits: bits.Len(uint(len(headers) - 1))}
	maxPhis := 0
	if l.p.Writable {
		maxPhis = 3
		p.registers = []string{"int", "int"}
	}
	if general {
		// The number of registers tells this layout apart from the older ones.
		maxPhis, p.general = maxWindowRegisters, true
		p.registers = slices.Repeat([]string{"int"}, minWindowRegisters)
	}
	var regions []map[*ssa.BasicBlock]bool
	for _, b := range blocks {
		if !slices.Contains(headers, b) {
			continue
		}
		phase, region, err := l.naturalLoop(b, maxPhis)
		if err != nil {
			return err
		}
		if !l.p.Writable {
			if !l.work.charge(len(region), maxIRSize) {
				return l.fail(b.Instrs[0], "excessive loop region expansion").because(errLimit)
			}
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
	case !l.p.Writable:
		// Ordinary value loops use dominance-order tags. Any transition
		// between headers is legal, including jumps between sibling loops.
		l.p.Version = wireVersion(explicitFuel)
	case general:
		// Tags follow dominance order here too.
	case len(headers) == 2:
		if !p.phases[0].header.Dominates(p.phases[1].header) {
			return l.fail(headers[0].Instrs[0], "writable loops must be nested or sequential")
		}
	case enclosed:
		p.registers = append(p.registers, "int")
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
		p.phases[i].slots = make([]ssa.Value, len(p.registers))
	}
	if err := l.allocateSlots(p, blocks); err != nil {
		return err
	}
	if l.structs != nil {
		l.p.Version = wireVersion(explicitFuel | branchStores)
	}
	l.header, l.loops = p.phases[0].header, p
	for range p.tagBits {
		l.p.Slots = append(l.p.Slots, "bool")
	}
	l.p.Slots = append(l.p.Slots, p.registers...)
	if l.p.WritableReceiver {
		l.p.Slots = append(l.p.Slots, l.p.Inputs[0])
		return nil
	}
	if l.p.Writable {
		l.p.Slots = append(l.p.Slots, "[]uint64")
	} else if len(l.p.Slots) == 0 {
		// A single stateless loop still has a Step. Use one inert bit.
		p.registers = []string{"bool"}
		p.phases[0].slots = []ssa.Value{nil}
		l.p.Slots = append(l.p.Slots, "bool")
	}
	return nil
}

// The liveness at a block starts after its phis, whose operands are read
// on predecessor edges. Arguments, constants, fixed package variables, values
// that follow from the constant arguments of a specialized function and the
// parts of a receiver that the method never changes need no state slots,
// because every visit computes the same value.
func (l *lowering) liveAfterPhis(blocks []*ssa.BasicBlock) (map[*ssa.BasicBlock]map[ssa.Value]bool, error) {
	budget := maxIRSize
	live := make(map[*ssa.BasicBlock]map[ssa.Value]bool, len(blocks))
	var add func(set map[ssa.Value]bool, v ssa.Value)
	add = func(set map[ssa.Value]bool, v ssa.Value) {
		if a, ok := v.(*ssa.IndexAddr); ok && !set[a] && l.followedElement(a) {
			root, _ := addressPath(heldBy(a.X))
			add(set, root)
			add(set, a.Index)
		}
		if load := l.followed(v); load != nil {
			v, _ = addressPath(load.X)
		}
		if _, ok := v.(ssa.Instruction); (ok || v != nil && l.isByteArray(v)) && !l.receiverStable(v) && !l.pointerStable(v) && l.unchangedCopy(v) == nil && !l.fixed(v) && l.folded(v) == nil {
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
				if _, ok := inst.(*ssa.Return); ok {
					for _, p := range l.lentParameters() {
						add(set, p) // The caller gets its final contents.
					}
				}
				if next, ok := inst.(*ssa.Next); ok {
					if it, ok := next.Iter.(*ssa.Range); ok {
						add(set, it.X) // Each step reads the string at the offset.
					}
				}
			}
			if !maps.Equal(set, live[b]) {
				// Sets grow monotonically. Bound the block/value pairs
				// retained by the fixed point before coloring registers.
				budget -= len(set) - len(live[b])
				if budget < 0 {
					return nil, l.fail(b.Instrs[0], "excessive loop liveness").because(errLimit)
				}
				live[b] = set
				changed = true
			}
		}
	}
	return live, nil
}

func (l *lowering) allocateSlots(loops *loopPlan, blocks []*ssa.BasicBlock) error {
	live, err := l.liveAfterPhis(blocks)
	if err != nil {
		return err
	}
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
			if l.folded(phi) != nil {
				continue
			}
			values = append(values, phi)
			set[phi] = true
		}
		if l.p.Writable && !loops.general && len(set) > len(loops.registers) {
			return l.fail(loop.phis[0], "too many live values at loop header")
		}
		maps.Copy(needed, set)
	}
	for _, v := range values {
		delete(needed, v)
	}
	for _, p := range l.lentParameters() {
		if needed[p] {
			values = append(values, p)
		}
	}
	for _, b := range blocks {
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok && needed[v] {
				values = append(values, v)
			}
		}
	}
	assigned := make(map[ssa.Value]int, len(values))
	kept := make([]ssa.Value, 0, len(l.structs))
	for _, v := range values {
		if a, ok := v.(*ssa.IndexAddr); ok && l.followedElement(a) {
			for i := range loops.phases {
				if loop := &loops.phases[i]; live[loop.header][v] {
					loop.elements = append(loop.elements, a)
				}
			}
			continue
		}
		if l.keepStruct(v) {
			kept = append(kept, v)
			continue
		}
		inst, _ := v.(ssa.Instruction)
		t := l.argument(v.Type())
		if l.isByteArray(v) {
			t = "[]uint8"
		} else if a, ok := v.(*ssa.Alloc); ok && t == "" && localAccesses(a, true) {
			if array := l.argument(derefType(a.Type())); isArray(array) {
				t = array // The loop keeps what the array holds.
			}
		}
		if l.readsBytes(v) {
			t = "string"
		}
		if m, ok := v.(*ssa.MakeMap); ok && l.projection[m] != nil {
			t = l.typ(m.Type().Underlying().(*types.Map).Elem())
		}
		if it, ok := v.(*ssa.Range); ok && l.typ(it.X.Type()) == "string" && l.p.genericLoop() {
			t = "int" // hidden byte offset carried by the string iterator
		} else if ok && isMap(l.argument(it.X.Type())) && l.p.genericLoop() {
			t = "int" // the number of keys visited so far
		}
		if !l.p.keptInLoop(t) || !scalarType(t) && !l.p.genericLoop() || l.p.Writable && t != "int" {
			if at := rangeOver(v); at != nil {
				return l.fail(at, rangeOther).because(errMapRange)
			}
			return l.fail(inst, "unsupported live value at loop header").because(errLoopValue)
		}
		occupied := make([]bool, len(loops.registers))
		for i, typ := range loops.registers {
			occupied[i] = typ != t
		}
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
			if l.p.Writable && (!loops.general || len(loops.registers) == maxWindowRegisters) {
				return l.fail(inst, "cannot assign live loop slots")
			}
			if (len(loops.registers)+1)*len(loops.phases) > maxIRSize {
				return l.fail(inst, "excessive loop state expansion").because(errLimit)
			}
			slot = len(loops.registers)
			loops.registers = append(loops.registers, t)
			for i := range loops.phases {
				loop := &loops.phases[i]
				loop.slots = append(loop.slots, nil)
			}
		}
		assigned[v] = slot
		for i := range loops.phases {
			loop := &loops.phases[i]
			if live[loop.header][v] {
				loop.slots[slot] = v
			}
		}
	}
	if len(l.structs) == 0 {
		return nil
	}
	// A struct has the same slot at every header, also where it is not needed, so
	// that Validate can follow it.
	l.p.StructSlots = slices.Repeat([]int{-1}, len(l.structs))
	for _, v := range kept {
		if (len(loops.registers)+1)*len(loops.phases) > maxIRSize {
			return l.fail(v.(ssa.Instruction), "excessive loop state expansion").because(errLimit)
		}
		l.p.StructSlots[l.structs[v]-1] = loops.tagBits + len(loops.registers)
		loops.registers = append(loops.registers, l.modelOf(v))
		for i := range loops.phases {
			loops.phases[i].slots = append(loops.phases[i].slots, v)
		}
	}
	return nil
}

func (l *lowering) loopStep(args bindings) (*Node, error) {
	if l.p.Writable {
		args[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: len(l.p.Slots) - 1}
	}
	if l.p.WritableReceiver {
		args[l.f.Params[0]] = &Expr{Op: "slot", Type: l.p.Inputs[0], ID: len(l.p.Slots) - 1}
	}
	l.inStep, l.facts = true, l.entryFacts
	trees := make([]*Node, len(l.loops.phases))
	for i := range l.loops.phases {
		loop := &l.loops.phases[i]
		env := maps.Clone(args)
		l.bindCopies(env)
		for j, v := range loop.slots {
			if v != nil {
				env[v] = &Expr{Op: "slot", Type: l.loops.registers[j], ID: l.loops.tagBits + j}
			}
		}
		l.bindFollowed(env)
		checks, err := l.bindElements(env, loop.elements)
		if err != nil {
			return nil, err
		}
		tree, err := l.walk(nil, loop.header, env, checks)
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
		// An incomplete final subtree may have no high half. Its unused
		// encodings are unreachable because loopNext emits only real tags.
		half := 1 << (l.loops.tagBits - bit - 1)
		if len(nodes) <= half {
			return selectTag(nodes, bit+1)
		}
		return &Node{Kind: "branch", Cond: &Expr{Op: "slot", Type: "bool", ID: bit},
			Yes: selectTag(nodes[half:], bit+1), No: selectTag(nodes[:half], bit+1)}
	}
	return selectTag(trees, 0), nil
}

func (l *lowering) loopNext(from *ssa.BasicBlock, loop *loopPhase, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	pred := slices.Index(loop.header.Preds, from)
	if pred < 0 {
		return nil, l.fail(loop.header.Instrs[0], "missing predecessor")
	}
	if !loop.header.Dominates(from) {
		loop.entered = true
		if l.pointers && !l.inStep {
			l.entryFacts, l.enteredLoop = loopFacts(l.entryFacts, !l.enteredLoop, l.facts), true
		}
	}
	if l.p.genericLoop() {
		if !l.work.charge(len(l.p.Slots), maxIRSize) {
			return nil, l.fail(loop.header.Instrs[0], "excessive loop transition expansion").because(errLimit)
		}
	}
	n := &Node{Kind: "next", Checks: checks}
	for bit := l.loops.tagBits - 1; bit >= 0; bit-- {
		n.Values = append(n.Values, &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(loop.tag&(1<<bit) != 0)})
	}
	for i, v := range loop.slots {
		if v == nil {
			n.Values = append(n.Values, l.zeroField(l.loops.registers[i], make(map[string]*Expr)))
			continue
		}
		if l.structs[v] != 0 {
			value := env[v]
			if value == nil {
				value = l.zeroRecord(l.loops.registers[i]) // not made yet
			}
			if err := l.nilWith(env, v); err != nil && !hasError(l.facts, err, false) {
				return nil, l.fail(v.(ssa.Instruction), "pointer to a new struct kept in a loop where its error may be non-nil")
			}
			n.Values = append(n.Values, value)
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
		if it, ok := v.(*ssa.Range); ok && isMap(l.argument(it.X.Type())) && passes(it, loop.header, from) {
			// The loop has just passed the key at this position, so the sum fits.
			value = &Expr{Op: "+", Type: "int", Args: []*Expr{value, {Op: "const", Type: "int", Value: "1"}}}
			l.p.locations.checks[value] = l.site(it)
			n.Checks = append(slices.Clone(n.Checks), value)
		}
		n.Values = append(n.Values, value)
	}
	if l.p.hasMemory() {
		n.Values = append(n.Values, l.projectRoots(env)...)
	}
	if l.structs != nil {
		n.ReceiverStores = stores
	}
	if l.p.WritableReceiver {
		n.Values = append(n.Values, env[l.f.Params[0]])
		n.ReceiverStores = stores
	}
	if l.p.Writable {
		n.Values = append(n.Values, env[nil])
		l.p.locations.exits[n] = l.site(loop.phis[0])
	} else {
		l.p.locations.exits[n] = l.loopSite(loop.header)
	}
	return n, nil
}

// keepStruct reports whether v is a local struct that a loop keeps from one
// visit to the next. It numbers one that has no methods called on it.
func (l *lowering) keepStruct(v ssa.Value) bool {
	if l.structs[v] != 0 {
		return true
	}
	if !l.mayKeepStruct(v) {
		return false
	}
	if l.structs == nil {
		l.structs = map[ssa.Value]int{}
	}
	l.structs[v] = len(l.structs) + 1
	return true
}

// mayKeepStruct reports whether a loop can keep the struct in v as a value. Where
// pointers are values too, the address of the struct must not become one.
func (l *lowering) mayKeepStruct(v ssa.Value) bool {
	a, ok := v.(*ssa.Alloc)
	if !ok || l.p.Writable || l.p.WritableReceiver || l.p.ReadOnlyReceiver || l.p.hasMemory() || l.pointers && !localAccesses(a, true) || l.callback != nil || l.borrow != nil {
		return false
	}
	return structPointer(a.Type()) != nil && l.typ(structPointer(a.Type())) != "" && l.checkLocalStruct(a) == nil
}
