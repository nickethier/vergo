package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/ssa"
)

// The model describes one run without other goroutines, so a lock has no effect
// on it:
//
//	func (c *Cache) Put(k string, v int) {
//		c.mu.Lock()
//		defer c.mu.Unlock()
//		c.items[k] = v
//	}
//
// The copy of such a method leaves out the calls of Lock and Unlock. That is right
// only if they return. Lock waits forever for a lock that the same code holds, and
// Unlock ends the program if nobody holds the lock. So checkLocks looks at every
// function that the root can reach, and accepts only code in which
//
//   - each function finds every lock free that it takes, and leaves it free,
//   - nothing copies or overwrites a lock while the function holds it, and
//   - nothing that runs meanwhile takes a lock with the same declaration, which
//     could be the same lock.
//
// Then all locks are free whenever a function starts, if those in the arguments of
// the root are. FreeLocksAssumption says so.

const (
	FreeLocksAssumptionKey = "free_locks"
	FreeLocksAssumption    = "A lock that the checked code takes is free when that code starts. Vergo checked that the code never takes a lock that it holds, and gives back each lock that it takes."
)

// takesLocks reports whether the model of p leaves out calls of Lock and Unlock.
func (p *Program) takesLocks() bool { return p.Erased&erasedLocks != 0 }

type lockKind struct {
	read, release bool
}

// lockMethod returns what a method of sync.Mutex or sync.RWMutex does. It is not
// ok for one that has no model here, such as TryLock.
func lockMethod(f *types.Func) (kind lockKind, isLock, ok bool) {
	if f == nil || f.Signature().Recv() == nil || !isLockType(derefType(f.Signature().Recv().Type())) {
		return kind, false, false
	}
	switch f.Name() {
	case "Lock":
		return kind, true, true
	case "Unlock":
		return lockKind{release: true}, true, true
	case "RLock":
		return lockKind{read: true}, true, true
	case "RUnlock":
		return lockKind{read: true, release: true}, true, true
	}
	return kind, true, false
}

func isLockType(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || named.Obj().Pkg() == nil || named.Obj().Pkg().Path() != "sync" {
		return false
	}
	return named.Obj().Name() == "Mutex" || named.Obj().Name() == "RWMutex"
}

// locks returns the declarations of the locks in a value of type t. A lock that
// is not in a field has the type itself as its declaration.
func locks(t types.Type) []any {
	var out []any
	var visit func(t types.Type, at any)
	visit = func(t types.Type, at any) {
		if isLockType(t) {
			out = append(out, at)
			return
		}
		switch u := t.Underlying().(type) {
		case *types.Struct:
			for f := range u.Fields() {
				visit(f.Type(), f.Origin())
			}
		case *types.Array:
			visit(u.Elem(), at)
		}
	}
	visit(t, nil)
	return out
}

// lockName is a lock as one function sees it. Two values can be the same lock
// only if they have the same declaration.
type lockName struct {
	root  ssa.Value
	path  string
	field any // the declaration, nil for a variable of its own
}

func nameLock(addr ssa.Value) (lockName, bool) {
	root, path := addressPath(addr)
	name := lockName{root: root, path: fmt.Sprint(path)}
	if a, ok := addr.(*ssa.FieldAddr); ok {
		st := derefType(a.X.Type()).Underlying().(*types.Struct)
		name.field = st.Field(a.Field).Origin()
		return name, true
	}
	_, local := addr.(*ssa.Alloc)
	return name, local
}

// heldLock says how a function holds a lock.
type heldLock struct {
	read     bool
	deferred bool // A deferred call gives it back.
}

type lockCheck struct {
	fset    *token.FileSet
	home    *types.Package
	touches map[*ssa.Function]map[any]bool
	values  map[any]bool // the locks that a function takes which the code uses as a value
}

// lockError says why the locks of some code have no model.
type lockError struct{ *instructionError }

func (e lockError) Unwrap() error { return e.instructionError }

func newLockError(fset *token.FileSet, pos token.Pos, msg string) error {
	return lockError{&instructionError{position: fset.PositionFor(pos, false), code: "unsupported_operation", message: msg, feature: FeatureMethod}}
}

// checkLocks returns the functions in the module of root whose locks a copy can
// leave out. It fails if one that root can reach uses locks in another way.
func checkLocks(root *ssa.Function) (map[*types.Func]bool, error) {
	c := &lockCheck{fset: root.Prog.Fset, home: root.Pkg.Pkg, touches: map[*ssa.Function]map[any]bool{}, values: map[any]bool{}}
	checked := map[*types.Func]bool{}
	reached, values := reachableCode(root, c.home)
	for f := range values {
		maps.Copy(c.values, c.touched(f))
	}
	for _, f := range reached {
		if err := c.function(f); err != nil {
			return nil, err
		}
		if obj, ok := f.Object().(*types.Func); ok {
			checked[obj.Origin()] = true
		}
	}
	return checked, nil
}

// reachableCode returns the functions in the module of home that f can run, and those
// among them that the code uses as values, also through an interface. Code from
// elsewhere can reach a lock of the module only through such values. Vergo rejects
// the locks that it has itself.
func reachableCode(f *ssa.Function, home *types.Package) (order []*ssa.Function, values map[*ssa.Function]bool) {
	values = map[*ssa.Function]bool{}
	seen := map[*ssa.Function]bool{}
	var add func(f *ssa.Function, value bool)
	add = func(f *ssa.Function, value bool) {
		if f == nil {
			return
		}
		if f.Origin() != nil {
			f = f.Origin()
		}
		if value {
			values[f] = true
		}
		if seen[f] {
			return
		}
		seen[f] = true
		if f.Pkg == nil {
			// The wrapper of a method has no package.
			if obj, ok := f.Object().(*types.Func); ok {
				add(f.Prog.FuncValue(obj), value)
			}
			return
		}
		if !sameModule(f.Pkg.Pkg, home) {
			return
		}
		buildBody(f)
		if len(f.Blocks) == 0 {
			return
		}
		order = append(order, f)
		var operands []*ssa.Value
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				var called *ssa.Value
				if c, ok := inst.(ssa.CallInstruction); ok {
					called = &c.Common().Value
				}
				for _, v := range inst.Operands(operands[:0]) {
					if g, ok := (*v).(*ssa.Function); ok {
						add(g, v != called)
					}
				}
				if x, ok := inst.(*ssa.MakeInterface); ok {
					for sel := range types.NewMethodSet(x.X.Type()).Methods() {
						if m, ok := sel.Obj().(*types.Func); ok {
							add(f.Prog.FuncValue(m.Origin()), true)
						}
					}
				}
			}
		}
	}
	add(f, false)
	return order, values
}

// touched returns the declarations of the locks that f, or a function that it
// calls, takes, copies or overwrites.
func (c *lockCheck) touched(f *ssa.Function) map[any]bool {
	if known := c.touches[f]; known != nil {
		return known
	}
	out := map[any]bool{}
	c.touches[f] = out
	order, _ := reachableCode(f, c.home)
	for _, g := range order {
		for _, b := range g.Blocks {
			for _, inst := range b.Instrs {
				if call, ok := inst.(ssa.CallInstruction); ok {
					if m, isLock, _ := lockCall(call.Common()); isLock {
						if name, ok := nameLock(m); ok {
							out[name.field] = true
						}
					}
				}
				for _, at := range copiedLocks(inst) {
					out[at] = true
				}
			}
		}
	}
	return out
}

// lockCall returns the address of the lock that a call takes or gives back.
func lockCall(c *ssa.CallCommon) (addr ssa.Value, isLock bool, kind lockKind) {
	f := c.StaticCallee()
	if f == nil || len(c.Args) == 0 {
		return nil, false, kind
	}
	obj, _ := f.Object().(*types.Func)
	kind, isLock, ok := lockMethod(obj)
	if !isLock {
		return nil, false, kind
	}
	if !ok {
		return nil, true, kind
	}
	return c.Args[0], true, kind
}

// copiedLocks returns the locks in a whole value that inst reads or writes.
func copiedLocks(inst ssa.Instruction) []any {
	var addr ssa.Value
	switch x := inst.(type) {
	case *ssa.Store:
		addr = x.Addr
	case *ssa.UnOp:
		if x.Op != token.MUL {
			return nil
		}
		addr = x.X
	default:
		return nil
	}
	t := derefType(addr.Type())
	if isLockType(t) {
		if name, ok := nameLock(addr); ok {
			return []any{name.field}
		}
	}
	return locks(t)
}

// function follows the locks through the blocks of f.
func (c *lockCheck) function(f *ssa.Function) error {
	if len(c.touched(f)) == 0 && !usesLocks(f) {
		return nil
	}
	states := map[*ssa.BasicBlock]map[lockName]heldLock{f.Blocks[0]: {}}
	for pending := []*ssa.BasicBlock{f.Blocks[0]}; len(pending) != 0; {
		b := pending[0]
		pending = pending[1:]
		held := maps.Clone(states[b])
		for _, inst := range b.Instrs {
			if err := c.step(inst, held); err != nil {
				return err
			}
		}
		for _, s := range b.Succs {
			old, seen := states[s]
			if !seen {
				states[s] = held
				pending = append(pending, s)
			} else if !maps.Equal(old, held) {
				return newLockError(c.fset, firstPosition(s, f), "whether a lock is held depends on the way to this statement")
			}
		}
	}
	return nil
}

func firstPosition(b *ssa.BasicBlock, f *ssa.Function) token.Pos {
	for _, inst := range b.Instrs {
		if _, phi := inst.(*ssa.Phi); !phi && inst.Pos().IsValid() {
			return inst.Pos()
		}
	}
	return f.Pos()
}

func usesLocks(f *ssa.Function) bool {
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if call, ok := inst.(ssa.CallInstruction); ok {
				if _, isLock, _ := lockCall(call.Common()); isLock {
					return true
				}
			}
		}
	}
	return false
}

func (c *lockCheck) step(inst ssa.Instruction, held map[lockName]heldLock) error {
	fail := func(msg string) error { return newLockError(c.fset, inst.Pos(), msg) }
	same := func(at any) bool {
		for name := range held {
			if name.field == at {
				return true
			}
		}
		return false
	}
	for _, at := range copiedLocks(inst) {
		if same(at) {
			return fail("a struct is copied or replaced while its lock is held")
		}
	}
	switch x := inst.(type) {
	case *ssa.RunDefers:
		maps.DeleteFunc(held, func(_ lockName, h heldLock) bool { return h.deferred })
	case *ssa.Return:
		if len(held) != 0 {
			return fail("the function returns while it holds a lock")
		}
	case *ssa.Go:
		return fail("go statement beside a lock")
	case ssa.CallInstruction:
		_, deferred := inst.(*ssa.Defer)
		addr, isLock, kind := lockCall(x.Common())
		if !isLock {
			if deferred {
				return fail("a deferred call beside a lock, other than the one that unlocks it")
			}
			return c.call(x.Common(), held, fail)
		}
		if addr == nil {
			return fail("a method of a lock other than Lock, Unlock, RLock and RUnlock")
		}
		name, ok := nameLock(addr)
		if !ok {
			return fail("a lock behind a pointer of its own, in a slice or in a package variable")
		}
		if !kind.release {
			if deferred {
				return fail("a deferred call that locks")
			}
			if same(name.field) {
				return fail("the code takes a lock while it may hold the same one, and would wait forever")
			}
			held[name] = heldLock{read: kind.read}
			return nil
		}
		h, ok := held[name]
		if !ok || h.deferred || h.read != kind.read {
			return fail("the code unlocks a lock that it may not hold")
		}
		if deferred {
			held[name] = heldLock{read: h.read, deferred: true}
		} else {
			delete(held, name)
		}
	}
	return nil
}

// call checks what runs while the function holds locks.
func (c *lockCheck) call(call *ssa.CallCommon, held map[lockName]heldLock, fail func(string) error) error {
	if len(held) == 0 {
		return nil
	}
	if _, builtin := call.Value.(*ssa.Builtin); builtin {
		return nil
	}
	taken := c.values
	if f := call.StaticCallee(); f != nil {
		taken = maps.Clone(c.touched(f))
		if passesCode(call) {
			maps.Copy(taken, c.values)
		}
	}
	for name := range held {
		if taken[name.field] {
			return fail("a call while a lock is held, which takes, copies or replaces a lock of the same struct type")
		}
	}
	return nil
}

// passesCode reports whether a call hands over a function or an interface, also
// inside another value.
func passesCode(call *ssa.CallCommon) bool {
	return slices.ContainsFunc(call.Args, func(a ssa.Value) bool {
		_, isBasic := a.Type().Underlying().(*types.Basic)
		return !isBasic
	})
}

// unlocked returns the statement that a copy has in place of a call of Lock or
// Unlock. Like the call, it panics if a nil pointer leads to the lock.
func (u *copyUnit) unlocked(s ast.Stmt) ast.Stmt {
	var call *ast.CallExpr
	switch s := s.(type) {
	case *ast.ExprStmt:
		call, _ = ast.Unparen(s.X).(*ast.CallExpr)
	case *ast.DeferStmt:
		call = s.Call
	}
	if call == nil {
		return nil
	}
	fun, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := u.src.info.Selections[fun]
	if sel == nil {
		return nil
	}
	if f, ok := sel.Obj().(*types.Func); !ok {
		return nil
	} else if _, _, ok := lockMethod(f); !ok {
		return nil
	}
	pos := call.Pos()
	if obj, _ := u.src.info.Defs[u.decl.Name].(*types.Func); !u.c.unlocked[obj] {
		u.fail(pos, "a lock in code that Vergo did not check")
	}
	x := u.expr(fun.X)
	t := u.typ(u.src.info.TypeOf(fun.X), pos)
	for _, i := range sel.Index()[:len(sel.Index())-1] {
		field := derefType(t).Underlying().(*types.Struct).Field(i)
		e := &ast.SelectorExpr{X: x, Sel: u.c.use(field, pos)}
		u.c.info.Selections[e] = u.c.chooseField(t, field)
		tv := u.c.addressable()
		tv.Type = field.Type()
		u.c.info.Types[e] = tv
		x, t = e, field.Type()
	}
	u.c.locks = true
	return &ast.AssignStmt{Lhs: []ast.Expr{&ast.Ident{NamePos: pos, Name: "_"}}, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{u.c.unary(token.AND, x, types.NewPointer(t), pos)}}
}
