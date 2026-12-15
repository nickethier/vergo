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
func mapRecordKey(elem string) string { return "record:map[bool]" + elem + ".BoolCounts" }

func mapLayout(elem string) Record {
	return Record{"BoolCounts", []Field{{"HasFalse", "bool"}, {"FalseCount", elem}, {"HasTrue", "bool"}, {"TrueCount", elem}}}
}

func mapSignature(sig *types.Signature) bool { return mapElement(sig) != "" }

func mapElement(sig *types.Signature) string {
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 {
		return ""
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
				return ""
			}
			count++
		} else if !scalarType(primitive(v.Type())) {
			return ""
		}
	}
	for v := range sig.Results().Variables() {
		if !scalarType(primitive(v.Type())) {
			return ""
		}
	}
	return elem
}

type mapPath struct {
	elem     string
	env      bindings
	presence map[ssa.Value]*Expr
	known    map[*Expr]bool
	states   [2]*Expr
	written  bool
}

func (l *lowering) lowerMaps(elem string) (*Program, error) {
	f := l.f
	mapRecord := mapRecordKey(elem)
	p := &Program{Version: 6, Bits: l.bits, TypeArgs: l.typeArguments(f.Signature), Package: f.Pkg.Pkg.Path(), Function: f.Name(), Records: map[string]Record{mapRecord: mapLayout(elem)}, Inputs: []string{"uintptr", "uintptr", mapRecord, mapRecord}}
	l.p = p
	l.initLocations()
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if _, ok := inst.(*ssa.Range); ok {
				return nil, l.fail(inst, "map iteration order is unspecified")
			}
		}
	}
	if len(f.Blocks) != 1 {
		return nil, l.fail(f.Blocks[0].Instrs[0], "unsupported map control flow")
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
	var paths [5]*Node
	budget := 1024
	for i, part := range identityCases() {
		l.objects = part
		s := mapPath{elem: elem, env: bindings{}, presence: map[ssa.Value]*Expr{}, known: map[*Expr]bool{}, states: [2]*Expr{snapshotArg(0, mapRecord), snapshotArg(1, mapRecord)}}
		for j, x := range f.Params[count:] {
			s.env[x] = &Expr{Op: "arg", Type: p.Inputs[j+4], ID: j + 4}
		}
		n, err := l.mapWalk(f.Blocks[0].Instrs, s, &budget)
		if err != nil {
			return nil, err
		}
		paths[i] = n
	}
	return identityDispatch(p, paths), nil
}

func (s mapPath) truth(e *Expr) (bool, bool) {
	if e.Op == "const" {
		return e.Value == "true", true
	}
	b, ok := s.known[e]
	return b, ok
}

// Split only when an access needs a key or a presence bit. Each child
// resumes at the access with its own bindings and immutable prior snapshots.
func (l *lowering) mapWalk(code []ssa.Instruction, s mapPath, budget *int) (*Node, error) {
	elem := s.elem
	for pc, inst := range code {
		*budget--
		if *budget < 0 {
			return nil, l.fail(inst, "map decision tree too large")
		}
		split := func(cond *Expr) (*Node, error) {
			t := s
			t.env = maps.Clone(s.env)
			t.presence = maps.Clone(s.presence)
			t.known = maps.Clone(s.known)
			t.known[cond] = true
			s.known[cond] = false
			yes, err := l.mapWalk(code[pc:], t, budget)
			if err != nil {
				return nil, err
			}
			no, err := l.mapWalk(code[pc:], s, budget)
			if err != nil {
				return nil, err
			}
			return &Node{Kind: "branch", Cond: cond, Yes: yes, No: no}, nil
		}
		value := func(x ssa.Value) *Expr {
			if e := s.env[x]; e != nil {
				return e
			}
			if _, ok := x.(*ssa.Const); ok {
				return l.value(nil, x)
			}
			return nil
		}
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
			if !ok || b.Name() != "delete" {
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
		case *ssa.BinOp:
			a, b := value(v.X), value(v.Y)
			if v.Op != token.ADD || l.typ(v.Type()) != elem || a == nil || b == nil {
				return nil, l.fail(inst, "unsupported map arithmetic")
			}
			s.env[v] = &Expr{Op: "+", Type: elem, Args: []*Expr{a, b}}
			continue
		case *ssa.Return:
			n := &Node{Kind: "return"}
			for _, r := range v.Results {
				e := value(r)
				if e == nil {
					return nil, l.fail(inst, "unsupported map result")
				}
				n.Values = append(n.Values, e)
			}
			for i, j := range l.objects {
				if j == absent {
					j = i
				}
				n.Values = append(n.Values, s.states[j])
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
		flag := func(b bool) *Expr { return &Expr{Op: "const", Type: "bool", Value: strconv.FormatBool(b)} }
		if obj == absent {
			if v, ok := inst.(*ssa.Lookup); ok {
				s.env[v], s.presence[v] = zero, flag(false)
				continue
			}
			if payload == nil {
				continue
			}
			if s.written {
				return nil, l.fail(inst, "nil map write after visible update")
			}
			n := &Node{Kind: "panic"}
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
			s.env[v], s.presence[v] = zero, flag(present)
			if present {
				s.env[v] = l.field(snapshot, offset+1)
			}
			continue
		}
		updated := l.mapFields(snapshot)
		updated.Args[offset] = flag(payload != nil)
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
