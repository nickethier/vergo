package core

import (
	"fmt"
	"go/token"
	"go/types"
	"reflect"
	"slices"

	"golang.org/x/tools/go/ssa"
)

const MemoryTripleAssumptionKey = "memory_triple"
const MemoryTripleAssumption = "The first three inputs are identities (zero means nil), followed by three snapshots and any scalar arguments. Equal nonzero identities share the first matching snapshot. Returns include all three final snapshots in pointer order, retaining nil placeholders. Allocation succeeds and concurrent access is excluded."

func tripleSignature(sig *types.Signature) *types.Named {
	p := sig.Params()
	if sig.Recv() != nil || sig.TypeParams().Len() != 0 || p.Len() < 3 {
		return nil
	}
	t, err := snapshotReceiver(p.At(0).Type())
	if err != nil {
		return nil
	}
	for i := 1; i < p.Len(); i++ {
		if i < 3 && !types.Identical(p.At(i).Type(), p.At(0).Type()) || i >= 3 && !scalarType(primitive(p.At(i).Type())) {
			return nil
		}
	}
	for r := range sig.Results().Variables() {
		if !scalarType(primitive(r.Type())) {
			return nil
		}
	}
	return t
}

// Extend a canonical prefix by nil, each distinct live root, or a new
// root. The order of the tests is also part of the serialized boundary.
type triplePart [3]int

func tripleTree(leaf func(triplePart) (*Node, error)) (*Node, error) {
	var visit func(triplePart, int, int) (*Node, error)
	visit = func(part triplePart, i, j int) (*Node, error) {
		if i == len(part) {
			return leaf(part)
		}
		for j >= 0 && j < i && part[j] != j {
			j++
		}
		part[i] = j
		if j == i {
			return visit(part, i+1, absent)
		}
		y, err := visit(part, i+1, absent)
		if err != nil {
			return nil, err
		}
		n, err := visit(part, i, j+1)
		if err != nil {
			return nil, err
		}
		return &Node{Kind: "branch", Cond: sameIdentity(i, j), Yes: y, No: n}, nil
	}
	return visit(triplePart{}, 0, absent)
}

func (p *Program) validateTriple(details map[string]recordDetails) error {
	n := len(p.Results)
	if len(p.Inputs) < 6 || n < 3 || !slices.Equal(p.Inputs[:3], []string{"uintptr", "uintptr", "uintptr"}) ||
		p.Inputs[3] != p.Inputs[4] || p.Inputs[4] != p.Inputs[5] || !details[p.Inputs[3]].snapshot || !p.hasData(p.Inputs[3]) ||
		!scalarTypes(p.Inputs[6:]) || !scalarTypes(p.Results[:n-3]) || !slices.Equal(p.Inputs[3:6], p.Results[n-3:]) {
		return fmt.Errorf("invalid memory triple boundary")
	}
	leaves := map[*Node]triplePart{}
	tree, _ := tripleTree(func(part triplePart) (*Node, error) {
		n := new(Node)
		leaves[n] = part
		return n, nil
	})
	var check func(*Node, *Node) bool
	check = func(actual, want *Node) bool {
		if part, ok := leaves[want]; ok {
			return p.validPath(actual, part[:], false)
		}
		return actual.Kind == "branch" && len(actual.Checks) == 0 && reflect.DeepEqual(actual.Cond, want.Cond) && check(actual.Yes, want.Yes) && check(actual.No, want.No)
	}
	if !check(p.Entry, tree) {
		return fmt.Errorf("invalid memory triple partition or snapshots")
	}
	return nil
}

// Only immutable transient references flow through joins and local link
// fields. The mutable snapshot remains bound to the canonical SSA root.
type tripleMemory struct {
	part    triplePart
	roots   []ssa.Value
	indices map[ssa.Value]int
}

func reference(id int) *Expr { return &Expr{Op: "local-reference", ID: id} }

func (m *tripleMemory) reference(env bindings, v ssa.Value) *Expr {
	if c, ok := v.(*ssa.Const); ok && c.IsNil() {
		return reference(absent)
	}
	if e := env[v]; e != nil && e.Op == "local-reference" {
		return e
	}
	if i, ok := m.indices[v]; ok {
		if i < 3 {
			i = m.part[i]
		}
		return reference(i)
	}
	return nil
}

func (g *graph) lowerTriple(f *ssa.Function, t *types.Named) (*Program, error) {
	p := &Program{Version: wireVersion(tripleSnapshots), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name()}
	m := &tripleMemory{}
	for _, x := range f.Params[:3] {
		m.roots = append(m.roots, x)
	}
	l := lowering{graph: g, f: f, p: p, triple: m, locals: map[ssa.Value]string{}, active: map[*ssa.BasicBlock]bool{}, seen: map[*ssa.BasicBlock]bool{}}
	l.initLocations()
	id := l.typ(t)
	p.Inputs = []string{"uintptr", "uintptr", "uintptr", id, id, id}
	for _, x := range f.Params[3:] {
		p.Inputs = append(p.Inputs, l.typ(x.Type()))
	}
	for x := range f.Signature.Results().Variables() {
		p.Results = append(p.Results, l.typ(x.Type()))
	}
	p.Results = append(p.Results, id, id, id)
	ptr := f.Params[0].Type()
	for _, block := range f.Blocks {
		for _, inst := range block.Instrs {
			switch v := inst.(type) {
			case *ssa.Alloc:
				if types.Identical(v.Type(), ptr) {
					m.roots = append(m.roots, v)
					continue
				}
				st, ok := v.Type().(*types.Pointer).Elem().Underlying().(*types.Struct)
				if !ok || !localAccesses(v, true) {
					return nil, l.fail(v, "unsupported local link")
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
			case *ssa.Return, *ssa.Jump, *ssa.If, *ssa.UnOp, *ssa.Field, *ssa.Store:
			default:
				return nil, l.fail(inst, "unsupported triple memory operation")
			}
		}
	}
	m.indices = make(map[ssa.Value]int, len(m.roots))
	for i, x := range m.roots {
		m.indices[x] = i
	}
	var err error
	p.Entry, err = tripleTree(func(part triplePart) (*Node, error) {
		m.part = part
		env := bindings{}
		for i, x := range f.Params {
			env[x] = &Expr{Op: "arg", Type: p.Inputs[i+3], ID: i + 3}
		}
		return l.walk(nil, f.Blocks[0], env, nil)
	})
	if err != nil {
		return nil, err
	}
	p.numberSites()
	return p, nil
}

func (l *lowering) tripleAccess(env bindings, inst ssa.Instruction) (*Node, bool, error) {
	m := l.triple
	var addr ssa.Value
	switch v := inst.(type) {
	case *ssa.Alloc:
		if types.Identical(v.Type(), l.f.Params[0].Type()) {
			env[v] = l.zeroRecord(l.p.Inputs[3])
		} else {
			fields := make([]*Expr, v.Type().(*types.Pointer).Elem().Underlying().(*types.Struct).NumFields())
			for i := range fields {
				fields[i] = reference(absent)
			}
			env[v] = &Expr{Op: "local-link", Args: fields}
		}
		return nil, true, nil
	case *ssa.BinOp:
		if x, y := m.reference(env, v.X), m.reference(env, v.Y); x != nil && y != nil {
			env[v] = boolLiteral((x.ID == y.ID) == (v.Op == token.EQL))
			return nil, true, nil
		}
	case *ssa.Field:
		if link := env[v.X]; link != nil && link.Op == "local-link" {
			env[v] = link.Args[v.Field]
			return nil, true, nil
		}
	case *ssa.FieldAddr:
		if e := env[v.X]; e != nil && e.Op == "local-link" {
			return nil, true, nil
		}
		addr = v.X
	case *ssa.UnOp:
		if v.Op == token.MUL {
			addr = v.X
		}
	case *ssa.Store:
		addr = v.Addr
	}
	// A value copy freezes the field bindings, while each field still
	// points to the live object. Field stores below replace the entire link.
	if link := env[addr]; addr != nil && link != nil && link.Op == "local-link" {
		switch v := inst.(type) {
		case *ssa.UnOp:
			env[v] = link
		case *ssa.Store:
			value := env[v.Val]
			if value == nil || value.Op != "local-link" {
				return nil, false, l.fail(inst, "unsupported link copy")
			}
			env[addr] = value
		default:
			return nil, false, l.fail(inst, "unsupported link use")
		}
		return nil, true, nil
	}
	if addr == nil {
		return nil, false, nil
	}
	for {
		field, ok := addr.(*ssa.FieldAddr)
		if !ok {
			break
		}
		if e := env[field.X]; e != nil && e.Op == "local-link" {
			switch v := inst.(type) {
			case *ssa.Store:
				ref := m.reference(env, v.Val)
				if ref == nil {
					return nil, false, l.fail(inst, "unresolved reference")
				}
				fields := slices.Clone(e.Args)
				fields[field.Field] = ref
				env[field.X] = &Expr{Op: "local-link", Args: fields}
			case *ssa.UnOp:
				env[v] = e.Args[field.Field]
			default:
				return nil, false, l.fail(inst, "unsupported link address")
			}
			return nil, true, nil
		}
		addr = field.X
	}
	ref := m.reference(env, addr)
	if ref == nil {
		return nil, false, l.fail(inst, "unresolved memory address")
	}
	if ref.ID == absent {
		if env[nil] != nil {
			return nil, false, l.fail(inst, "nil dereference after an externally visible store")
		}
		n := &Node{Kind: "panic"}
		l.p.locations.exits[n] = l.site(inst)
		return n, true, nil
	}
	if _, write := inst.(*ssa.Store); write && ref.ID < 3 {
		env[nil] = ref
	}
	return nil, false, nil
}
