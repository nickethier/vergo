package core

import (
	"fmt"
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

const MemoryPairAssumptionKey = "memory_pair"
const MemoryPairAssumption = "The first two inputs are object identities (zero means nil), followed by their snapshots and any scalar arguments. Equal nonzero identities share the first snapshot. Return values are followed by the two final snapshots in pointer order. A nil slot keeps its placeholder. The caller excludes concurrent access."

const MemoryTripleAssumptionKey = "memory_triple"
const MemoryTripleAssumption = "The first three inputs are identities (zero means nil), followed by three snapshots and any scalar arguments. Equal nonzero identities share the first matching snapshot. Returns include all three final snapshots in pointer order, retaining nil placeholders. Allocation succeeds and concurrent access is excluded."

const MemoryRootsAssumptionKey = "memory_roots"
const MemoryRootsAssumption = "The leading uintptr inputs are object identities (zero means nil), followed by their snapshots in order and any scalar arguments. Equal nonzero identities share the first matching snapshot. Final snapshots follow the return values in pointer order, retaining nil placeholders. Allocation succeeds and concurrent access is excluded."

// Record boundaries admit a homogeneous prefix of pointers, including a
// pointer receiver. A single receiver keeps its non-nil receiver contract.
type recordBoundary struct {
	elem  *types.Named
	width int
}

func recordSignature(sig *types.Signature) recordBoundary {
	if sig.TypeParams().Len() != 0 || sig.Variadic() {
		return recordBoundary{}
	}
	first := sig.Recv()
	count := 1
	if first == nil {
		if sig.Params().Len() == 0 {
			return recordBoundary{}
		}
		first = sig.Params().At(0)
		count = 0
	}
	t, err := snapshotReceiver(first.Type())
	if err != nil {
		return recordBoundary{}
	}
	scalar := false
	for x := range sig.Params().Variables() {
		if !scalar && types.Identical(first.Type(), x.Type()) {
			count++
		} else if t := primitive(x.Type()); scalarType(t) || t == "string" {
			scalar = true
		} else {
			return recordBoundary{}
		}
	}
	for x := range sig.Results().Variables() {
		if !scalarType(primitive(x.Type())) {
			return recordBoundary{}
		}
	}
	if sig.Recv() != nil && count == 1 {
		return recordBoundary{}
	}
	return recordBoundary{t, count}
}

const absent = -1

func identity(i int) *Expr {
	if i == absent {
		return &Expr{Op: "const", Type: "uintptr", Value: "0"}
	}
	return &Expr{Op: "arg", Type: "uintptr", ID: i}
}
func sameIdentity(i, j int) *Expr {
	return &Expr{Op: "==", Type: "bool", Args: []*Expr{identity(i), identity(j)}}
}

// Keep the historical operand order of the two-root wire format.
func identityCondition(width, i, j int) *Expr {
	if width == 2 && j != absent {
		return sameIdentity(j, i)
	}
	return sameIdentity(i, j)
}

// Enumerate nil, each distinct live cell, then fresh. Each leaf is a
// symbolic execution with immutable references and branch-local contents.
// Build the entry and (if present) step together to retain call-site order.
// Charge prefixes, even for functions that inspect no pointers.
func (l *lowering) dispatchIdentities(width int, leaf func() (*Node, *Node, error)) error {
	if width > maxIRDepth {
		return fmt.Errorf("memory boundary exceeds IR depth")
	}
	l.objects = make([]int, width)
	var visit func(int, int) (*Node, *Node, error)
	visit = func(i, j int) (*Node, *Node, error) {
		if !l.work.charge(1, maxIRSize) {
			return nil, nil, refusal{fmt.Errorf("excessive memory partition expansion"), errLimit}
		}
		if i == width {
			return leaf()
		}
		for j >= 0 && j < i && l.objects[j] != j {
			j++
		}
		l.objects[i] = j
		if j == i {
			return visit(i+1, absent)
		}
		yes, ys, err := visit(i+1, absent)
		if err != nil {
			return nil, nil, err
		}
		no, ns, err := visit(i, j+1)
		if err != nil {
			return nil, nil, err
		}
		branch := func(y, n *Node) *Node {
			if y == nil {
				return nil
			}
			return &Node{Kind: "branch", Cond: identityCondition(width, i, j), Yes: y, No: n}
		}
		return branch(yes, no), branch(ys, ns), nil
	}
	var err error
	l.p.Entry, l.p.Step, err = visit(0, absent)
	if err == nil {
		l.p.numberSites()
	}
	return err
}

// The wire width can exceed the source root count: even a single map
// has two historical snapshot slots. Give padding a private binding key
// outside the source address index so it cannot shadow a scalar argument.
func (l *lowering) snapshotBoundary(count, width int, elem string) error {
	p, f := l.p, l.f
	l.store = newSnapshotStore(f, count, elem)
	for range width - count {
		l.store.cells = append(l.store.cells, new(ssa.Parameter))
	}
	for range width {
		p.Inputs = append(p.Inputs, "uintptr")
	}
	for range width {
		p.Inputs = append(p.Inputs, elem)
	}
	for _, x := range f.Params[count:] {
		p.Inputs = append(p.Inputs, l.typ(x.Type()))
	}
	for x := range f.Signature.Results().Variables() {
		if p.HasMaps() {
			if _, ok := l.resolve(x.Type()).Underlying().(*types.Map); ok {
				payload := p.Records[elem].Fields[1].Type
				key := mapResultKey(payload)
				p.Records[key] = mapResultLayout(payload)
				p.Results = append(p.Results, key)
				continue
			}
		}
		p.Results = append(p.Results, l.typ(x.Type()))
	}
	for range width {
		p.Results = append(p.Results, elem)
	}
	return l.planMemoryLoop()
}

// Each identity partition starts entry and step from independent stores.
func (l *lowering) walkSnapshots(count int, walk func(*ssa.BasicBlock, bindings) (*Node, error)) error {
	return l.dispatchIdentities(l.p.MemoryWidth(), func() (*Node, *Node, error) {
		entry, err := walk(l.f.Blocks[0], l.memoryBindings(count, false))
		if err != nil || l.loops == nil {
			return entry, nil, err
		}
		step, err := walk(l.header, l.memoryBindings(count, true))
		return entry, step, err
	})
}

func (g *graph) lowerRecords(f *ssa.Function, boundary recordBoundary) (*Program, error) {
	t, width := boundary.elem, boundary.width
	feature := recordSnapshots
	switch width {
	case 2:
		feature = pairSnapshots
	case 3:
		feature = tripleSnapshots
	}
	name := f.Name()
	if f.Signature.Recv() != nil {
		name = t.Obj().Name() + "." + name
	}
	p := &Program{Version: wireVersion(feature), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: name}
	l := lowering{graph: g, f: f, p: p, locals: map[ssa.Value]string{}, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
	l.callees = map[*ssa.Function]int{}
	g.nilable = true
	g.active[f] = true
	defer delete(g.active, f)
	l.initLocations()
	id := l.typ(t)
	ptr := f.Params[0].Type()
	call, err := l.findPointerCalls(ptr)
	if err != nil {
		return nil, err
	}

	if err := l.snapshotBoundary(width, width, id); err != nil {
		return nil, err
	}
	if call != nil && l.loops != nil {
		return nil, l.fail(call, "pointer method called through a pointer input in a function with a loop").because(errBorrow)
	}
	for _, block := range f.Blocks {
		for _, inst := range block.Instrs {
			switch v := inst.(type) {
			case *ssa.Alloc:
				if l.loops != nil {
					return nil, l.fail(v, "allocation across memory loop iterations")
				}
				if types.Identical(v.Type(), ptr) {
					l.store.add(v)
					continue
				}
				st, ok := v.Type().(*types.Pointer).Elem().Underlying().(*types.Struct)
				if !ok || !localAccesses(v, true) {
					return nil, l.fail(v, "unsupported local link")
				}
				// Nonescaping value temporaries remain local snapshots, with
				// no observable pointer identity.
				if !v.Heap && l.typ(v.Type().(*types.Pointer).Elem()) != "" {
					continue
				}
				for field := range st.Fields() {
					if !types.Identical(field.Type(), ptr) || field.Name() == "_" {
						return nil, l.fail(v, "unsupported reference field")
					}
				}
			case *ssa.FieldAddr:
				if !localAccesses(v, true) {
					return nil, l.fail(v, "escaping field address")
				}
			case *ssa.Phi:
				if !types.Identical(v.Type(), ptr) && !scalarType(l.typ(v.Type())) {
					return nil, l.fail(v, "unsupported memory phi")
				}
			case *ssa.BinOp:
				if v.Op == token.QUO || v.Op == token.REM || (v.Op == token.SHL || v.Op == token.SHR) && signedWidth(l.typ(v.Y.Type()), p.Bits) > 0 {
					return nil, l.fail(v, "potentially panicking memory arithmetic")
				}
			case *ssa.Call:
				if writerTarget(v) != nil {
					p.FailureState = true
				}
			case *ssa.Extract:
				if _, ok := v.Tuple.(*ssa.Call); !ok {
					return nil, l.fail(v, "unsupported memory operation")
				}
			case *ssa.Return, *ssa.Jump, *ssa.If, *ssa.UnOp, *ssa.Field, *ssa.Store, *ssa.Convert, *ssa.ChangeType:
			default:
				return nil, l.fail(inst, "unsupported memory operation")
			}
		}
	}

	// Keep provisional failure state until every branch has run. A later
	// partition may fault after a visible write even if the first did not.
	l.beforeCheck = make(map[*Expr][]*Expr)
	err = l.walkSnapshots(width, func(b *ssa.BasicBlock, env bindings) (*Node, error) {
		return l.walk(nil, b, env, nil)
	})
	if err != nil {
		return nil, err
	}
	// Only an acyclic caller can drop the failure convention when guards
	// rule out panic. Loops always carry all snapshots across visits.
	if p.FailureState && (p.genericLoop() || summarizeEffects(p).MayPanic) {
		l.attachFailures(p.Entry)
		l.attachFailures(p.Step)
	} else {
		p.FailureState = false
		p.trimFailureState(p.Entry)
	}
	return p, nil
}

func (p *Program) validateMemory(details map[string]recordDetails) error {
	sig := p.signature()
	snapshots := sig.snapshots()
	state := snapshots[0]
	text := func(t string) bool { return t == "string" }
	// Loops and maps carry only scalars.
	if (p.HasMaps() || p.genericLoop()) && slices.ContainsFunc(p.Inputs, func(t string) bool { return p.holds(t, text) }) {
		return fmt.Errorf("string in a memory loop or map")
	}
	if slices.ContainsFunc(sig.arguments(), func(t string) bool { return !scalarType(t) && !text(t) }) || (!p.HasMaps() && !scalarTypes(sig.values())) ||
		!slices.Equal(snapshots, sig.postState()) || !details[state].snapshot || !p.hasData(state) {
		return fmt.Errorf("invalid memory boundary")
	}
	for i, t := range snapshots {
		if p.Inputs[i] != "uintptr" || t != state {
			return fmt.Errorf("invalid memory object %d", i)
		}
	}
	if p.HasMaps() {
		valid := false
		for _, elem := range []string{"uint16", "uint64", "uintptr"} {
			key := mapRecordKey(elem)
			if state == key && reflect.DeepEqual(p.Records[key], mapLayout(elem)) {
				key := mapResultKey(elem)
				valid = scalarTypes(sig.values()) || slices.Equal(sig.values(), []string{key}) && reflect.DeepEqual(p.Records[key], mapResultLayout(elem))
				break
			}
		}
		if !valid {
			return fmt.Errorf("invalid map snapshot layout")
		}
	}
	return p.validatePartition(p.Entry)
}

func (p *Program) hasData(t string) bool {
	if scalarType(t) {
		return true
	}
	for _, f := range p.Records[t].Fields {
		if p.hasData(f.Type) {
			return true
		}
	}
	return false
}

// Check serialized branches as we consume them. Never construct an
// exponential expected tree from an untrusted root count.
func (p *Program) validatePartition(root *Node) error {
	if !p.eachPartition(root, func(n *Node, part []int) bool { return p.validPath(n, part, root == p.Step) }) {
		return fmt.Errorf("invalid memory partition or snapshots")
	}
	return nil
}

// eachPartition calls leaf below the branches that compare the pointers. It
// reports whether they have the only valid shape and every leaf is valid.
func (p *Program) eachPartition(root *Node, leaf func(*Node, []int) bool) bool {
	part := make([]int, p.MemoryWidth())
	var check func(*Node, int, int) bool
	check = func(n *Node, i, j int) bool {
		if i == len(part) {
			return leaf(n, part)
		}
		for j >= 0 && j < i && part[j] != j {
			j++
		}
		part[i] = j
		if j == i {
			return check(n, i+1, absent)
		}
		return n.Kind == "branch" && len(n.Checks) == 0 && reflect.DeepEqual(n.Cond, identityCondition(len(part), i, j)) &&
			check(n.Yes, i+1, absent) && check(n.No, i, j+1)
	}
	return check(root, 0, absent)
}

// Identities cannot contribute to data. Only live canonical snapshots
// may occur in computations. A step reads live snapshots only from its slots.
// Inactive slots retain the original argument on every exit.
func (p *Program) validPath(n *Node, part []int, step bool) bool {
	width := len(part)
	var valid func(*Expr) bool
	valid = func(e *Expr) bool {
		if e.Op == "slot" && e.ID >= len(p.Slots)-width {
			i := e.ID - len(p.Slots) + width
			return part[i] == i
		}
		if e.Op == "arg" {
			return e.ID >= 2*width || !step && e.ID >= width && part[e.ID-width] == e.ID-width
		}
		if e.Op == "/" || e.Op == "%" || signedShiftCheck(e) || isCollection(e.Type) && e.Type != "string" {
			return false
		}
		for _, a := range e.Args {
			if !valid(a) {
				return false
			}
		}
		return true
	}
	validState := func(state []*Expr) bool {
		for i, slot := range part {
			e := state[i]
			if slot == absent {
				if !reflect.DeepEqual(e, &Expr{Op: "arg", Type: p.Inputs[width], ID: i + width}) {
					return false
				}
			} else if !valid(e) || slot != i && !reflect.DeepEqual(e, state[slot]) {
				return false
			}
		}
		return true
	}
	for _, state := range n.OnFailure {
		if !validState(state) {
			return false
		}
	}
	for _, e := range n.Checks {
		if !valid(e) || (!checkedArithmetic(e) && e.Op != "call") {
			return false
		}
	}
	if n.Kind == "branch" {
		return valid(n.Cond) && p.validPath(n.Yes, part, step) && p.validPath(n.No, part, step)
	}
	if n.Kind == "propagate" && !p.validProjection(n, part) {
		return false
	}
	if n.Kind == "panic" || n.Kind == "propagate" {
		return slices.Contains(part, absent) && (!p.FailureState || validState(n.Values))
	}
	k := len(n.Values) - width
	if p.HasMaps() && n.Kind == "return" && k == 1 && !scalarType(p.Results[0]) {
		result := n.Values[0]
		if result.Op != "struct" || len(result.Args) != 2 || result.Args[0].Op != "const" {
			return false
		}
		origin, err := strconv.Atoi(result.Args[0].Value)
		if err != nil || origin < 0 || origin > width+1 {
			return false
		}
		switch {
		case origin == 0:
			if !reflect.DeepEqual(result.Args[1], (&lowering{p: p}).zeroRecord(p.Inputs[width])) {
				return false
			}
		case origin <= width:
			i := origin - 1
			if part[i] != i || !reflect.DeepEqual(result.Args[1], n.Values[k+i]) {
				return false
			}
		}
	}
	for _, e := range n.Values[:k] {
		if !valid(e) {
			return false
		}
	}
	return validState(n.Values[k:])
}
