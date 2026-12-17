package core

import (
	"fmt"
	"go/token"
	"go/types"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const MemoryPairAssumptionKey = "memory_pair"
const MemoryPairAssumption = "The first two inputs are object identities (zero means nil), followed by their snapshots and any scalar arguments. Equal nonzero identities share the first snapshot. Return values are followed by the two final snapshots in pointer order. A nil slot keeps its placeholder. The caller excludes concurrent access."

func pairSignature(sig *types.Signature) *types.Named {
	if sig.TypeParams().Len() != 0 {
		return nil
	}
	params := sig.Params()
	first := sig.Recv()
	second := 0
	if first == nil {
		if params.Len() < 2 {
			return nil
		}
		first = params.At(0)
		second = 1
	}
	if params.Len() <= second || !types.Identical(first.Type(), params.At(second).Type()) {
		return nil
	}
	t, err := snapshotReceiver(first.Type())
	if err != nil {
		return nil
	}
	for i := second + 1; i < params.Len(); i++ {
		if !scalarType(primitive(params.At(i).Type())) {
			return nil
		}
	}
	for v := range sig.Results().Variables() {
		if !scalarType(primitive(v.Type())) {
			return nil
		}
	}
	return t
}

// The five partitions exhaust the observable relationships between two
// pointers to nonzero-sized records. Each non-nil root names its storage
// binding. A shared root always uses the first binding.
type partition [2]int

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
func snapshotArg(i int, t string) *Expr { return &Expr{Op: "arg", Type: t, ID: i + 2} }

func identityCases() [5]partition {
	return [5]partition{{absent, absent}, {absent, 1}, {0, absent}, {0, 0}, {0, 1}}
}

func partitionTree(paths [5]*Node) *Node {
	branch := func(a, b int, y, n *Node) *Node {
		return &Node{Kind: "branch", Cond: sameIdentity(a, b), Yes: y, No: n}
	}
	return branch(0, absent, branch(1, absent, paths[0], paths[1]), branch(1, absent, paths[2], branch(0, 1, paths[3], paths[4])))
}
func identityDispatch(p *Program, paths [5]*Node) *Program {
	p.Entry = partitionTree(paths)
	p.numberSites()
	return p
}

func (g *graph) lowerPair(f *ssa.Function, t *types.Named) (*Program, error) {
	name := f.Name()
	if f.Signature.Recv() != nil {
		name = t.Obj().Name() + "." + name
	}
	p := &Program{Version: wireVersion(pairSnapshots), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: name}
	l := lowering{graph: g, f: f, p: p, locals: map[ssa.Value]string{}, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
	l.callees = map[*ssa.Function]int{}
	g.active[f] = true
	defer delete(g.active, f)
	l.initLocations()
	id := l.typ(t)
	p.Inputs = []string{"uintptr", "uintptr", id, id}
	for _, x := range f.Params[2:] {
		p.Inputs = append(p.Inputs, l.typ(x.Type()))
	}
	for x := range f.Signature.Results().Variables() {
		p.Results = append(p.Results, l.typ(x.Type()))
	}
	p.Results = append(p.Results, id, id)
	// Only direct loads, stores, scalar control flow and pointer comparison.
	// In particular a pointer may cross a call only as a checked reader or writer input.
	for _, block := range f.Blocks {
		for _, inst := range block.Instrs {
			switch v := inst.(type) {
			case *ssa.FieldAddr:
				if !localAccesses(v, true) {
					return nil, l.fail(inst, "escaping field address")
				}
			case *ssa.Phi:
				if !scalarType(l.typ(v.Type())) {
					return nil, l.fail(inst, "unsupported memory phi")
				}
			case *ssa.BinOp:
				if v.Op == token.QUO || v.Op == token.REM || (v.Op == token.SHL || v.Op == token.SHR) && signedWidth(l.typ(v.Y.Type()), p.Bits) > 0 {
					return nil, l.fail(inst, "potentially panicking memory arithmetic")
				}
			case *ssa.Call:
				if writerTarget(v) != nil {
					p.FailureState = true
				}
			case *ssa.Return, *ssa.Jump, *ssa.If, *ssa.UnOp, *ssa.Field, *ssa.Store, *ssa.Alloc, *ssa.Convert, *ssa.ChangeType:
			default:
				return nil, l.fail(inst, "unsupported memory operation")
			}
		}
	}
	if err := l.planPairLoop(); err != nil {
		return nil, err
	}
	if p.FailureState {
		l.beforeCheck = make(map[*Expr][]*Expr)
	}
	cases := identityCases()
	var paths, steps [5]*Node
	for i, part := range cases {
		l.objects = part
		env := bindings{}
		for j, x := range f.Params {
			if j < 2 {
				env[x] = snapshotArg(j, id)
			} else {
				env[x] = &Expr{Op: "arg", Type: p.Inputs[j+2], ID: j + 2}
			}
		}
		n, err := l.walk(nil, f.Blocks[0], env, nil)
		if err != nil {
			return nil, err
		}
		paths[i] = n
		if l.loops != nil {
			env = bindings{}
			for j, x := range f.Params[2:] {
				env[x] = &Expr{Op: "arg", Type: p.Inputs[j+4], ID: j + 4}
			}
			states := l.pairSlots(env)
			env[f.Params[0]], env[f.Params[1]] = states[0], states[1]
			steps[i], err = l.walk(nil, l.header, env, nil)
			if err != nil {
				return nil, err
			}
		}
	}
	if l.loops != nil {
		p.Step = partitionTree(steps)
	}
	identityDispatch(p, paths)
	// Only an acyclic caller can drop the failure convention when guards
	// rule out panic. Loops always carry both snapshots across visits.
	if p.FailureState && (p.genericLoop() || summarizeEffects(p).MayPanic) {
		l.attachFailures(p.Entry)
		l.attachFailures(p.Step)
	} else {
		p.FailureState = false
	}
	return p, nil
}

func (l *lowering) object(v ssa.Value) (int, bool) {
	for i, x := range l.f.Params[:min(2, len(l.f.Params))] {
		if v == x {
			return l.objects[i], true
		}
	}
	if c, ok := v.(*ssa.Const); ok && c.IsNil() {
		return absent, true
	}
	return 0, false
}

// Resolve an access at its SSA instruction, preserving the order of loads
// and stores. The nil binding marks paths that have committed a write.
func (l *lowering) memoryAccess(env bindings, inst ssa.Instruction) (*Node, error) {
	var addr ssa.Value
	switch v := inst.(type) {
	case *ssa.FieldAddr:
		addr = v.X
	case *ssa.UnOp:
		if v.Op == token.MUL {
			addr = v.X
		}
	case *ssa.Store:
		addr = v.Addr
	}
	if addr == nil {
		return nil, nil
	}
	for {
		field, ok := addr.(*ssa.FieldAddr)
		if !ok {
			break
		}
		addr = field.X
	}
	obj, ok := l.object(addr)
	if !ok {
		return nil, nil
	}
	if obj == absent {
		if env[nil] != nil && !l.p.FailureState {
			return nil, l.fail(inst, "nil dereference after an externally visible store")
		}
		n := &Node{Kind: "panic"}
		if l.p.FailureState {
			n.Values = l.pointerState(env)
		}
		l.p.locations.exits[n] = l.site(inst)
		return n, nil
	}
	if _, write := inst.(*ssa.Store); write {
		env[nil] = env[l.f.Params[obj]]
	}
	return nil, nil
}

func (p *Program) validatePair(details map[string]recordDetails) error {
	if p.HasMaps() {
		valid := false
		for _, elem := range []string{"uint16", "uint64"} {
			key := mapRecordKey(elem)
			if len(p.Inputs) >= 4 && p.Inputs[2] == key && reflect.DeepEqual(p.Records[key], mapLayout(elem)) {
				valid = true
				break
			}
		}
		if !valid {
			return fmt.Errorf("invalid map snapshot layout")
		}
	}
	n := len(p.Results)
	if len(p.Inputs) < 4 || n < 2 ||
		p.Inputs[0] != "uintptr" || p.Inputs[1] != "uintptr" || p.Inputs[2] != p.Inputs[3] || !details[p.Inputs[2]].snapshot ||
		!scalarTypes(p.Inputs[4:]) || !scalarTypes(p.Results[:n-2]) || !slices.Equal(p.Inputs[2:4], p.Results[n-2:]) {
		return fmt.Errorf("invalid memory pair boundary")
	}
	if !p.hasData(p.Inputs[2]) {
		return fmt.Errorf("zero-sized memory object")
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

func (p *Program) validatePartition(root *Node) error {
	branch := func(x *Node, i, j int) bool {
		return x.Kind == "branch" && len(x.Checks) == 0 && reflect.DeepEqual(x.Cond, sameIdentity(i, j))
	}
	if !branch(root, 0, absent) || !branch(root.Yes, 1, absent) || !branch(root.No, 1, absent) || !branch(root.No.No, 0, 1) {
		return fmt.Errorf("invalid memory partition")
	}
	for _, c := range []struct {
		node *Node
		part partition
	}{
		{root.Yes.Yes, partition{absent, absent}}, {root.Yes.No, partition{absent, 1}},
		{root.No.Yes, partition{0, absent}}, {root.No.No.Yes, partition{0, 0}}, {root.No.No.No, partition{0, 1}},
	} {
		if !p.validPath(c.node, c.part[:], root == p.Step) {
			return fmt.Errorf("inconsistent memory snapshots for %v", c.part)
		}
	}
	return nil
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
		if e.Op == "/" || e.Op == "%" || signedShiftCheck(e) || isCollection(e.Type) {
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
	if n.Kind == "panic" || n.Kind == "propagate" {
		return slices.Contains(part, absent) && (!p.FailureState || validState(n.Values))
	}
	k := len(n.Values) - width
	for _, e := range n.Values[:k] {
		if !valid(e) {
			return false
		}
	}
	return validState(n.Values[k:])
}

// identityTest evaluates equality inside the current alias partition. Only
// caller-owned roots and nil can carry an identity in a snapshot model.
func (l *lowering) identityTest(v *ssa.BinOp) *Expr {
	if v.Op != token.EQL && v.Op != token.NEQ {
		return nil
	}
	x, xok := l.object(v.X)
	y, yok := l.object(v.Y)
	if !xok || !yok {
		return nil
	}
	return boolLiteral((x == y) == (v.Op == token.EQL))
}
