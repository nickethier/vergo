package core

import (
	"go/token"
	"go/types"
	"maps"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A Boolean key domain admits an exact finite representation. The payload
// under an unset presence bit is ignored, including on noncanonical inputs.
func mapRecordKey(elem string) string {
	if elem == "uintptr" {
		elem = "*uint64"
	}
	return "record:map[bool]" + elem + ".BoolCounts"
}

func mapLayout(elem string) Record {
	return Record{Name: "BoolCounts", Fields: []Field{{"HasFalse", "bool"}, {"FalseCount", elem}, {"HasTrue", "bool"}, {"TrueCount", elem}}}
}

// A copied pointer is an opaque identity, never a numeric address.
// Its pointee belongs to the caller. Dereference is outside this model.
func mapElement(t types.Type) string {
	if ptr, ok := types.Unalias(t).(*types.Pointer); ok && types.Identical(ptr.Elem(), types.Typ[types.Uint64]) {
		return "uintptr"
	}
	switch e := primitive(t); e {
	case "uint16", "uint64":
		return e
	}
	return ""
}

func mapResultKey(elem string) string { return mapRecordKey(elem) + ".MapResult" }
func mapResultLayout(elem string) Record {
	return Record{Name: "MapResult", Fields: []Field{{"Origin", "uint8"}, {"Contents", mapRecordKey(elem)}}}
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
				elem = mapElement(m.Elem())
			}
			if i != count || count == 2 || primitive(m.Key()) != "bool" || elem == "" || mapElement(m.Elem()) != elem {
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
			if sig.Results().Len() == 1 && types.Identical(v.Type().Underlying(), sig.Params().At(0).Type().Underlying()) {
				return entryBoundary{mapElem: elem, mapRoots: count}
			}
			return entryBoundary{mapResult: v}
		}
		if !scalarType(primitive(v.Type())) {
			return entryBoundary{}
		}
	}
	return entryBoundary{mapElem: elem, mapRoots: count}
}

const maxMapWork = 1024

type mapPath struct {
	elem     string
	env      bindings
	presence map[ssa.Value]*Expr
	known    map[*Expr]bool
}

func newMapPath(env bindings, elem string) mapPath {
	return mapPath{env: env, elem: elem, presence: map[ssa.Value]*Expr{}, known: map[*Expr]bool{}}
}

func (l *lowering) lowerMaps(elem string, count int) (*Program, error) {
	f := l.f
	mapRecord := mapRecordKey(elem)
	p := &Program{Version: wireVersion(pairSnapshots | mapSnapshots), Bits: l.bits, TypeArgs: l.typeArguments(f.Signature), Package: f.Pkg.Pkg.Path(), Function: f.Name(), Records: map[string]Record{mapRecord: mapLayout(elem)}}
	l.p = p
	l.callees = make(map[*ssa.Function]int)
	l.active = make(map[*ssa.BasicBlock]bool)
	l.graph.active[f] = true
	defer delete(l.graph.active, f)
	l.initLocations()
	var allocations []*ssa.MakeMap
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			switch v := inst.(type) {
			case *ssa.MakeMap:
				if v.Reserve != nil || !types.Identical(v.Type().Underlying(), f.Params[0].Type().Underlying()) {
					return nil, l.fail(v, "unsupported map allocation")
				}
				if err := l.checkLiteral(v); err != nil {
					return nil, err
				}
				allocations = append(allocations, v)
			case *ssa.Range:
				return nil, l.fail(inst, "map iteration order is unspecified")
			case *ssa.Phi:
				if !scalarType(l.typ(v.Type())) {
					return nil, l.fail(inst, "unsupported map phi")
				}
			}
		}
	}
	if err := l.snapshotBoundary(count, p.MemoryWidth(), mapRecord); err != nil {
		return nil, err
	}
	for _, m := range allocations {
		if l.loops != nil {
			return nil, l.fail(m, "allocation in map loop")
		}
		l.store.add(m)
	}
	var work expansionWork
	err := l.walkSnapshots(count, func(b *ssa.BasicBlock, env bindings) (*Node, error) {
		return l.mapBlock(nil, b, newMapPath(env, elem), &work)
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
		return l.loopNext(from, &l.loops.phases[0], s.env, nil, nil)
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
		case *ssa.MakeMap:
			s.env[v] = l.zeroRecord(l.store.elem)
			continue
		case *ssa.MakeInterface:
			return nil, l.fail(v, "unsupported map interface conversion")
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
				e, err := l.compositionCall(s.env, v)
				if err != nil {
					return nil, err
				}
				s.env[v] = e
				if l.p.hasMemory() {
					if summarizeEffects(l.p.callee(e.ID)).MayPanic {
						l.p.FailureState = true
					}
					n.OnFailure = append(n.OnFailure, l.projectRoots(s.env))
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
				if l.p.HasMaps() && l.p.Results[0] == mapResultKey(elem) {
					obj, ok := l.object(r)
					if !ok {
						return nil, l.fail(v, "unresolved returned map identity")
					}
					n.Values = append(n.Values, l.returnedMap(s, obj))
					continue
				}
				e := value(r)
				if e == nil {
					return nil, l.fail(inst, "unsupported map result")
				}
				n.Values = append(n.Values, e)
			}
			if l.p.hasMemory() {
				n.Values = append(n.Values, l.projectRoots(s.env)...)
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
			l.snapshotPanic(n, s.env, inst)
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
		snapshot := liveCell(l.store.cells[obj], l.store.elem).load(s.env)
		if snapshot == nil {
			return nil, l.fail(inst, "unbound map snapshot")
		}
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
		if !l.writeSnapshot(s.env, obj, updated) {
			return nil, l.fail(inst, "invalid map update")
		}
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

// identityTest compares nil, canonical caller roots and private cells.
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

// Relative origins cannot collide with caller tokens. Exactly one map
// escapes, so all private cells share a single fresh-result tag.
func (l *lowering) returnedMap(s mapPath, obj int) *Expr {
	origin := 0
	var contents *Expr
	if obj == absent {
		contents = l.zeroRecord(l.store.elem)
	} else {
		origin = min(obj+1, len(l.objects)+1)
		contents = s.env[l.store.cells[obj]]
	}
	return &Expr{Op: "struct", Type: mapResultKey(s.elem), Args: []*Expr{{Op: "const", Type: "uint8", Value: strconv.Itoa(origin)}, contents}}
}
