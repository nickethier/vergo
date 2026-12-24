package core

import (
	"go/token"
	"go/types"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// Store layout is shared by all paths. Contents live in the path's SSA
// bindings, keyed by the canonical cell. A fork copies the bindings, not the
// immutable values. Fresh allocations are disjoint from every incoming root.
type snapshotStore struct {
	elem  string
	cells []ssa.Value
	index map[ssa.Value]int
}

func newSnapshotStore(f *ssa.Function, width int, elem string) *snapshotStore {
	m := &snapshotStore{elem: elem, index: make(map[ssa.Value]int)}
	for _, v := range f.Params[:width] {
		m.add(v)
	}
	return m
}

func (m *snapshotStore) add(v ssa.Value) {
	m.index[v] = len(m.cells)
	m.cells = append(m.cells, v)
}

// Phi and link fields carry an immutable typed reference, never the cell's
// current contents. References are transient and cannot enter the value IR.
func (m *snapshotStore) ref(id int) *Expr { return &Expr{Op: "local-reference", Type: m.elem, ID: id} }

// The index names physical cells. The active partition maps each source
// root to its canonical cell and leaves private allocations unaliased.
func (l *lowering) object(v ssa.Value) (int, bool) {
	if c, ok := v.(*ssa.Const); ok && c.IsNil() {
		return absent, true
	}
	i, ok := l.store.index[v]
	if ok && i < len(l.objects) {
		i = l.objects[i]
	}
	return i, ok
}

func (l *lowering) reference(env bindings, v ssa.Value) *Expr {
	m := l.store
	if v == nil || !types.Identical(v.Type(), m.cells[0].Type()) {
		return nil
	}
	if e := env[v]; e != nil && e.Op == "local-reference" && e.Type == m.elem && e.ID >= absent && e.ID < len(m.cells) && (e.ID == absent || e.ID >= len(l.objects) || l.objects[e.ID] == e.ID) {
		return e
	}
	if i, ok := l.object(v); ok {
		return m.ref(i)
	}
	return nil
}

// A nil access after a visible store must expose the last committed
// snapshots. Private allocations do not count as caller-visible writes.
func (l *lowering) writeSnapshot(env bindings, obj int, next *Expr) bool {
	if !liveCell(l.store.cells[obj], l.store.elem).write(env, next) {
		return false
	}
	if obj < len(l.objects) {
		env[nil] = next
	}
	return true
}

func (l *lowering) snapshotPanic(n *Node, env bindings, inst ssa.Instruction) {
	if env[nil] != nil {
		l.p.FailureState = true
	}
	n.Kind = "panic"
	n.Values = l.projectRoots(env)
	l.p.locations.exits[n] = l.site(inst)
}

type recordAddress struct {
	cell int
	path []int
}

func (l *lowering) address(env bindings, v ssa.Value) (recordAddress, bool) {
	root, path := addressPath(v)
	ref := l.reference(env, root)
	if ref == nil {
		return recordAddress{}, false
	}
	return recordAddress{ref.ID, path}, true
}

// Resolve against the live value at the actual load or store. Replacing a
// field rebuilds only its ancestor records, so earlier loads remain copies.
func (l *lowering) memoryAccess(env bindings, inst ssa.Instruction, stores *[]ReceiverStore) (*Node, bool, error) {
	m := l.store
	var addr ssa.Value
	switch v := inst.(type) {
	case *ssa.Alloc:
		if _, ok := m.index[v]; ok {
			env[v] = l.zeroRecord(m.elem)
			l.logSnapshot(stores, m.index[v], nil, env[v])
		} else if !v.Heap && l.typ(v.Type().(*types.Pointer).Elem()) != "" {
			return nil, false, nil
		} else {
			fields := make([]*Expr, v.Type().(*types.Pointer).Elem().Underlying().(*types.Struct).NumFields())
			for i := range fields {
				fields[i] = m.ref(absent)
			}
			env[v] = &Expr{Op: "local-link", Args: fields}
		}
		return nil, true, nil
	case *ssa.BinOp:
		if v.Op == token.EQL || v.Op == token.NEQ {
			x, y := l.reference(env, v.X), l.reference(env, v.Y)
			if x != nil && y != nil {
				env[v] = boolLiteral((x.ID == y.ID) == (v.Op == token.EQL))
				return nil, true, nil
			}
		}
	case *ssa.Field:
		if e := env[v.X]; e != nil && e.Op == "local-link" {
			env[v] = e.Args[v.Field]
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
	if addr == nil {
		return nil, false, nil
	}
	// Local links are immutable vectors of references. Copying a vector
	// freezes its fields, while the referenced cells remain live.
	if link := env[addr]; link != nil && link.Op == "local-link" {
		switch v := inst.(type) {
		case *ssa.UnOp:
			env[v] = link
		case *ssa.Store:
			value := env[v.Val]
			if value == nil || value.Op != "local-link" {
				return nil, false, l.fail(v, "unsupported link copy")
			}
			env[addr] = value
		default:
			return nil, false, l.fail(inst, "unsupported link use")
		}
		return nil, true, nil
	}
	if a, ok := addr.(*ssa.FieldAddr); ok {
		if e := env[a.X]; e != nil && e.Op == "local-link" {
			switch v := inst.(type) {
			case *ssa.Store:
				ref := l.reference(env, v.Val)
				if ref == nil {
					return nil, false, l.fail(inst, "unresolved reference")
				}
				fields := slices.Clone(e.Args)
				fields[a.Field] = ref
				env[a.X] = &Expr{Op: "local-link", Args: fields}
			case *ssa.UnOp:
				env[v] = e.Args[a.Field]
			default:
				return nil, false, l.fail(inst, "unsupported link address")
			}
			return nil, true, nil
		}
	}
	a, ok := l.address(env, addr)
	if !ok {
		// A private value allocation may only be reached through its
		// compiler-resolved field path. Delegate to localRecord.
		root, _ := addressPath(addr)
		if _, local := root.(*ssa.Alloc); local && env[root] != nil && env[root].Type != "" {
			return nil, false, nil
		}
		return nil, false, l.fail(inst, "unresolved memory address")
	}
	if a.cell == absent {
		n := &Node{}
		l.snapshotPanic(n, env, inst)
		return n, true, nil
	}
	snapshot := liveCell(m.cells[a.cell], m.elem).load(env)
	if snapshot == nil {
		return nil, false, l.fail(inst, "unbound memory cell")
	}
	switch v := inst.(type) {
	case *ssa.UnOp:
		for _, i := range a.path {
			snapshot = l.field(snapshot, i)
		}
		env[v] = snapshot
	case *ssa.Store:
		value := l.value(env, v.Val)
		if value == nil {
			return nil, false, l.fail(v, "unsupported memory store")
		}
		next := l.updateRecord(snapshot, a.path, value)
		if !l.writeSnapshot(env, a.cell, next) {
			return nil, false, l.fail(v, "invalid memory store")
		}
		l.logSnapshot(stores, a.cell, a.path, value)
	}
	return nil, true, nil
}
