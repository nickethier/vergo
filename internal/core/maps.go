package core

import (
	"go/token"
	"go/types"
	"maps"

	"golang.org/x/tools/go/ssa"
)

// A Boolean key domain admits an exact finite representation. The payload
// under an unset presence bit is ignored, including on noncanonical inputs.
func mapRecordKey(elem string) string { return "record:map[bool]" + elem + ".BoolCounts" }

func mapLayout(elem string) Record {
	return Record{"BoolCounts", []Field{{"HasFalse", "bool"}, {"FalseCount", elem}, {"HasTrue", "bool"}, {"TrueCount", elem}}}
}

func mapBoundary(sig *types.Signature) entryBoundary {
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 {
		return entryBoundary{}
	}
	count := 0
	var elem string
	for i := range sig.Params().Len() {
		v := sig.Params().At(i)
		if m, ok := v.Type().Underlying().(*types.Map); ok {
			if i == 0 {
				elem = primitive(m.Elem())
			}
			if i != count || count == 2 || primitive(m.Key()) != "bool" || primitive(m.Elem()) != elem || (elem != "uint16" && elem != "uint64") {
				return entryBoundary{}
			}
			count++
		} else if !scalarType(primitive(v.Type())) {
			return entryBoundary{}
		}
	}
	for v := range sig.Results().Variables() {
		// A map result needs an identity of its own. Do not fall back
		// to blaming a parameter that fits the snapshot model.
		if _, ok := v.Type().Underlying().(*types.Map); ok && elem != "" {
			return entryBoundary{mapResult: v}
		}
		if !scalarType(primitive(v.Type())) {
			return entryBoundary{}
		}
	}
	return entryBoundary{mapElem: elem}
}

const maxMapWork = 1024

type mapPath struct {
	elem     string
	env      bindings
	presence map[ssa.Value]*Expr
	known    map[*Expr]bool
	states   [2]*Expr
	written  bool
}

func (s *mapPath) snapshot(i int) *Expr { return s.states[i] }

func (l *lowering) lowerMaps(elem string) (*Program, error) {
	f := l.f
	mapRecord := mapRecordKey(elem)
	p := &Program{Version: wireVersion(pairSnapshots | mapSnapshots), Bits: l.bits, TypeArgs: l.typeArguments(f.Signature), Package: f.Pkg.Pkg.Path(), Function: f.Name(), Records: map[string]Record{mapRecord: mapLayout(elem)}, Inputs: []string{"uintptr", "uintptr", mapRecord, mapRecord}}
	l.p = p
	l.callees = make(map[*ssa.Function]int)
	l.active = make(map[*ssa.BasicBlock]bool)
	l.graph.active[f] = true
	defer delete(l.graph.active, f)
	l.initLocations()
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.Range:
				return nil, l.fail(inst, "map iteration order is unspecified")
			case *ssa.Phi:
				if !scalarType(l.typ(v.Type())) {
					return nil, l.fail(inst, "unsupported map phi")
				}
			}
		}
	}
	count := 0
	for _, x := range f.Params {
		if _, ok := l.resolve(x.Type()).Underlying().(*types.Map); ok {
			count++
			continue
		}
		p.Inputs = append(p.Inputs, l.typ(x.Type()))
	}
	for v := range f.Signature.Results().Variables() {
		p.Results = append(p.Results, l.typ(v.Type()))
	}
	p.Results = append(p.Results, mapRecord, mapRecord)
	if err := l.planMemoryLoop(); err != nil {
		return nil, err
	}
	var work expansionWork
	err := l.dispatchIdentities(2, func() (*Node, *Node, error) {
		var step *Node
		s := mapPath{elem: elem, env: bindings{}, presence: map[ssa.Value]*Expr{}, known: map[*Expr]bool{}, states: [2]*Expr{{Op: "arg", Type: mapRecord, ID: 2}, {Op: "arg", Type: mapRecord, ID: 3}}}
		for j, x := range f.Params[count:] {
			s.env[x] = &Expr{Op: "arg", Type: p.Inputs[j+4], ID: j + 4}
		}
		n, err := l.mapBlock(nil, f.Blocks[0], s, &work)
		if err != nil {
			return nil, nil, err
		}
		if l.loops != nil {
			s.env = bindings{}
			for j, x := range f.Params[count:] {
				s.env[x] = &Expr{Op: "arg", Type: p.Inputs[j+4], ID: j + 4}
			}
			s.known = map[*Expr]bool{}
			s.presence = map[ssa.Value]*Expr{}
			s.states = [2]*Expr(l.memorySlots(s.env))
			step, err = l.mapBlock(nil, l.header, s, &work)

		}
		return n, step, err
	})
	if err != nil {
		return nil, err
	}
	p.trimFailureState(p.Entry)
	return p, nil
}

func (s mapPath) fork() mapPath {
	s.env = maps.Clone(s.env)
	s.presence = maps.Clone(s.presence)
	s.known = maps.Clone(s.known)
	return s
}

func (s mapPath) truth(e *Expr) (bool, bool) {
	if e.Op == "const" {
		return e.Value == "true", true
	}
	b, ok := s.known[e]
	return b, ok
}

// Enter a real SSA block once per path. Key and presence splits resume
// inside the same block, without rebinding phis or replaying prior calls.
func (l *lowering) mapBlock(from, b *ssa.BasicBlock, s mapPath, work *expansionWork) (*Node, error) {
	if b == l.header && from != nil {
		n, err := l.loopNext(from, &l.loops.phases[0], s.env, nil)
		if err == nil {
			n.Values = append(n.Values, l.projectRoots(s.snapshot)...)
		}
		return n, err
	}
	if l.active[b] {
		return nil, l.fail(b.Instrs[0], "unsupported map loop")
	}
	l.active[b] = true
	defer delete(l.active, b)
	start := 0
	if b == l.header {
		start = len(l.loops.phases[0].phis)
	} else if from != nil {
		var err error
		start, err = l.bindPhis(from, b, s.env)
		if err != nil {
			return nil, err
		}
		if !work.charge(start, maxMapWork) {
			return nil, l.fail(b.Instrs[0], "map decision tree too large")
		}
	}
	return l.mapWalk(b.Instrs[start:], s, work)
}

// An SSA branch advances to its successor. A synthetic key or presence
// branch resumes at the same access with the condition resolved.
func (l *lowering) mapWalk(code []ssa.Instruction, s mapPath, work *expansionWork) (*Node, error) {
	elem := s.elem
	n := &Node{}
	// A jump or a known condition introduces no new IR node. Preserve
	// checks from the current block before those of the chosen successor.
	follow := func(b *ssa.BasicBlock, edge int) (*Node, error) {
		next, err := l.mapBlock(b, b.Succs[edge], s, work)
		if err != nil {
			return nil, err
		}
		next.OnFailure = append(n.OnFailure, next.OnFailure...)
		next.Checks = append(n.Checks, next.Checks...)
		return next, nil
	}
	for pc, inst := range code {
		if !work.charge(1, maxMapWork) {
			return nil, l.fail(inst, "map decision tree too large")
		}
		split := func(cond *Expr) (*Node, error) {
			return walkBranch(n, cond, s, mapPath.fork, func(path mapPath, edge int) (*Node, error) {
				path.known[cond] = edge == 0
				if _, branch := inst.(*ssa.If); branch {
					b := inst.Block()
					return l.mapBlock(b, b.Succs[edge], path, work)
				}
				return l.mapWalk(code[pc:], path, work)
			})
		}
		value := l.operands(s.env)
		var root, key ssa.Value
		var payload *Expr
		switch v := inst.(type) {
		case *ssa.Lookup:
			root, key = v.X, v.Index
		case *ssa.MapUpdate:
			root, key, payload = v.Map, v.Key, value(v.Value)
			if payload == nil {
				return nil, l.fail(inst, "unsupported map value")
			}
		case *ssa.Call:
			b, ok := v.Call.Value.(*ssa.Builtin)
			if !ok {
				e, err := l.compositionCall(s.env, v, s.states)
				if err != nil {
					return nil, err
				}
				s.env[v] = e
				if l.p.HasMemoryPair() {
					if summarizeEffects(l.p.callee(e.ID)).MayPanic {
						l.p.FailureState = true
					}
					n.OnFailure = append(n.OnFailure, l.projectRoots(s.snapshot))
				}
				n.Checks = append(n.Checks, e)
				continue
			}
			if b.Name() != "delete" {
				return nil, l.fail(inst, "unsupported map call")
			}
			root, key = v.Call.Args[0], v.Call.Args[1]
		case *ssa.Extract:
			if s.presence[v.Tuple] == nil {
				return nil, l.fail(inst, "unsupported tuple")
			}
			s.env[v] = s.env[v.Tuple]
			if v.Index == 1 {
				s.env[v] = s.presence[v.Tuple]
			}
			continue
		case *ssa.UnOp:
			e := unary(v, value)
			if e == nil || requiresCheck(e) {
				return nil, l.fail(inst, "unsupported map unary operation")
			}
			s.env[v] = e
			continue
		case *ssa.BinOp:
			if result := l.identityTest(v); l.p.HasMaps() && result != nil {
				s.env[v] = result
				continue
			}
			e := l.binary(v, value)
			if e == nil {
				return nil, l.fail(inst, "unsupported map arithmetic")
			}
			comparison := e.Type == "bool" && scalarType(e.Args[0].Type)
			counter := l.loops != nil && (v.Op == token.SUB || v.Op == token.ADD) && scalarType(e.Type) && !requiresCheck(e)
			if !comparison && !counter && !(v.Op == token.ADD && e.Type == elem) {
				return nil, l.fail(inst, "unsupported map arithmetic")
			}
			s.env[v] = e
			continue
		case *ssa.Jump:
			return follow(v.Block(), 0)
		case *ssa.If:
			cond := value(v.Cond)
			if cond == nil {
				return nil, l.fail(inst, "unsupported map branch")
			}
			if bit, known := s.truth(cond); known {
				if bit {
					return follow(v.Block(), 0)
				}
				return follow(v.Block(), 1)
			}
			return split(cond)
		case *ssa.Return:
			n.Kind = "return"
			for _, r := range v.Results {
				e := value(r)
				if e == nil {
					return nil, l.fail(inst, "unsupported map result")
				}
				n.Values = append(n.Values, e)
			}
			if l.p.HasMemoryPair() {
				n.Values = append(n.Values, l.projectRoots(s.snapshot)...)
			}
			l.p.locations.exits[n] = l.site(inst)
			return n, nil
		default:
			return nil, l.fail(inst, "unsupported map operation")
		}
		obj, ok := l.object(root)
		k := value(key)
		if !ok || k == nil || k.Type != "bool" {
			return nil, l.fail(inst, "unsupported map access")
		}
		zero := &Expr{Op: "const", Type: elem, Value: "0"}
		if obj == absent {
			if v, ok := inst.(*ssa.Lookup); ok {
				s.env[v], s.presence[v] = zero, boolLiteral(false)
				continue
			}
			if payload == nil {
				continue
			}
			if s.written {
				l.p.FailureState = true
			}
			n.Kind = "panic"
			n.Values = l.projectRoots(s.snapshot)
			l.p.locations.exits[n] = l.site(inst)
			return n, nil
		}
		bit, known := s.truth(k)
		if !known {
			return split(k)
		}
		offset := 0
		if bit {
			offset = 2
		}
		snapshot := s.states[obj]
		if v, ok := inst.(*ssa.Lookup); ok {
			has := s.presence[v]
			if has == nil {
				has = l.field(snapshot, offset)
				s.presence[v] = has
			}
			present, known := s.truth(has)
			if !known {
				return split(has)
			}
			s.env[v], s.presence[v] = zero, boolLiteral(present)
			if present {
				s.env[v] = l.field(snapshot, offset+1)
			}
			continue
		}
		updated := l.mapFields(snapshot)
		updated.Args[offset] = boolLiteral(payload != nil)
		if payload == nil {
			payload = zero
		}
		updated.Args[offset+1] = payload
		s.states[obj] = updated
		s.written = true
	}
	return nil, l.fail(code[0], "missing map return")
}

func (l *lowering) mapFields(snapshot *Expr) *Expr {
	e := &Expr{Op: "struct", Type: snapshot.Type}
	for i := range 4 {
		e.Args = append(e.Args, l.field(snapshot, i))
	}
	return e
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
