package core

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/mod/module"
	"golang.org/x/tools/go/ssa"
)

const (
	borrowed    = "[]uint64"
	owned       = "owned64"
	localView   = "window64"
	writtenView = "written64" // intermediate snapshot consumed only by copyAt
)

func storageSignature(s *types.Signature) bool {
	if s.Results().Len() != 1 || primitive(s.Results().At(0).Type()) != borrowed || s.TypeParams().Len() != 0 || s.RecvTypeParams().Len() != 0 {
		return false
	}
	if s.Recv() != nil && primitive(s.Recv().Type()) != borrowed {
		return false
	}
	for x := range s.Params().Variables() {
		if primitive(x.Type()) != borrowed {
			return false
		}
	}
	return s.Recv() != nil || s.Params().Len() > 0
}

// Local views share the current immutable expression for their backing
// object. Only growth separates their subsequent write histories.
type storageEnv map[ssa.Value]*Expr

func storageRoot(x *Expr) *Expr {
	for x.Op == "window" || x.Op == "refresh" {
		x = x.Args[0]
	}
	return x
}

func (env storageEnv) update(root, next *Expr) {
	for k, e := range env {
		if e.Type != owned && e.Type != localView {
			continue
		}
		switch {
		case storageRoot(e) != root:
			// A proven growth split gives each side a distinct private
			// root. An unresolved append observer cannot survive a write.
			if storageRoot(e).Op == "observe" {
				delete(env, k)
			}
		case e == root:
			env[k] = next
		default:
			env[k] = &Expr{Op: "refresh", Type: localView, Args: []*Expr{next, e}}
		}
	}
}

func (env storageEnv) get(x ssa.Value) *Expr {
	if c, ok := x.(*ssa.Const); ok && c.Value != nil {
		typ := primitive(c.Type())
		if typ == "bool" && c.Value.Kind() == constant.Bool || (typ == "uint64" || typ == "int") && c.Value.Kind() == constant.Int {
			return &Expr{Op: "const", Type: typ, Value: c.Value.ExactString()}
		}
	}
	return env[x]
}

func lowerStorage(f *ssa.Function, bits int) (*Program, error) {
	p := &Program{Version: wireVersion(backingStorage), Function: f.Name(), Package: f.Pkg.Pkg.Path(), Bits: bits, Results: []string{borrowed}}
	if r := f.Signature.Recv(); r != nil {
		p.Function = types.Unalias(r.Type()).(*types.Named).Obj().Name() + "." + p.Function
	}
	l := lowering{f: f, p: p}
	env := storageEnv{}
	for i, x := range f.Params {
		p.Inputs = append(p.Inputs, borrowed)
		env[x] = &Expr{Op: "arg", Type: borrowed, ID: i}
	}
	var header *ssa.BasicBlock
	for _, b := range f.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) {
				if header != nil && header != s {
					return nil, fmt.Errorf("multiple storage loops")
				}
				header = s
			}
		}
	}
	l.header = header
	l.initLocations()
	var phis []*ssa.Phi
	if header != nil {
		for _, i := range header.Instrs {
			if x, ok := i.(*ssa.Phi); ok {
				phis = append(phis, x)
			}
		}
	}
	// One static helper site can have multiple normal exits. Bind each
	// result to the same caller suffix, without charging a loop visit.
	type continuation struct {
		writes bool
		resume func(storageEnv, *Expr, int) (*Node, error)
	}
	var helper *ssa.Call
	var work expansionWork
	var walk func(*lowering, *ssa.BasicBlock, *ssa.BasicBlock, storageEnv, int, int, *continuation) (*Node, error)
	walk = func(l *lowering, prev, b *ssa.BasicBlock, e storageEnv, depth, start int, ret *continuation) (*Node, error) {
		if depth > maxIRDepth || !work.charge(len(b.Instrs), maxIRSize) {
			return nil, fmt.Errorf("storage graph too large")
		}
		n := &Node{}
		edge := slices.Index(b.Preds, prev)
		if b == header && prev != nil {
			n.Kind = "next"
			p.locations.exits[n] = p.locations.loop
			for _, x := range phis {
				a := e.get(x.Edges[edge])
				if a == nil {
					return nil, l.fail(x, "unavailable storage phi")
				}
				n.Values = append(n.Values, a)
			}
			if len(p.Slots) == 0 {
				for _, a := range n.Values {
					p.Slots = append(p.Slots, a.Type)
				}
			}
			return n, nil
		}
		for index := start; index < len(b.Instrs); index++ {
			i := b.Instrs[index]
			var v *Expr
			switch x := i.(type) {
			case *ssa.Phi:
				if b != header {
					return nil, l.fail(i, "storage join outside loop")
				}
				continue
			case *ssa.ChangeType:
				if primitive(l.resolve(x.Type())) != borrowed || primitive(l.resolve(x.X.Type())) != borrowed {
					return nil, l.fail(i, "unsupported storage conversion")
				}
				v = e.get(x.X)
			case *ssa.Alloc:
				// SSA spells a constant-capacity make as new([m]T)[:n].
				if len(*x.Referrers()) != 1 {
					return nil, l.fail(i, "escaping array")
				}
				view, ok := (*x.Referrers())[0].(*ssa.Slice)
				if !ok || view.X != x || view.Low != nil || view.Max != nil || view.High == nil || primitive(view.Type()) != borrowed {
					return nil, l.fail(i, "expected direct allocation window")
				}
				continue
			case *ssa.MakeSlice:
				for _, a := range e {
					if a.Type == owned {
						return nil, l.fail(i, "multiple live allocations")
					}
				}
				if primitive(x.Type()) != borrowed {
					return nil, l.fail(i, "unsupported allocation")
				}
				v = &Expr{Op: "alloc", Type: owned, Args: []*Expr{e.get(x.Len), e.get(x.Cap)}}
			case *ssa.Slice:
				if base, ok := x.X.(*ssa.Alloc); ok {
					for _, a := range e {
						if a.Type == owned {
							return nil, l.fail(i, "multiple live allocations")
						}
					}
					array, ok := base.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array)
					if !ok {
						return nil, l.fail(i, "expected array")
					}
					m := &Expr{Op: "const", Type: "int", Value: strconv.FormatInt(array.Len(), 10)}
					v = &Expr{Op: "alloc", Type: owned, Args: []*Expr{e.get(x.High), m}}
					break
				}
				a := e.get(x.X)
				if a == nil {
					return nil, l.fail(i, "expired slice")
				}
				lo, hi, m := e.get(x.Low), e.get(x.High), e.get(x.Max)
				if x.Low == nil {
					lo = &Expr{Op: "const", Type: "int", Value: "0"}
				}
				if x.High == nil {
					hi = &Expr{Op: "len", Type: "int", Args: []*Expr{a}}
				}
				if x.Max == nil {
					m = &Expr{Op: "cap", Type: "int", Args: []*Expr{a}}
				}
				typ := borrowed
				if a.Type != borrowed {
					typ = localView
				}
				v = &Expr{Op: "window", Type: typ, Args: []*Expr{a, lo, hi, m}}
			case *ssa.IndexAddr:
				if !localAccesses(x, false) {
					return nil, l.fail(i, "escaping storage address")
				}
				v = storageRead(e.get(x.X), e.get(x.Index))
			case *ssa.UnOp:
				addr, ok := x.X.(*ssa.IndexAddr)
				if x.Op != token.MUL || !ok || e[addr] == nil {
					return nil, l.fail(i, "expected indexed load")
				}
				// Dereference the latest snapshot of the checked address.
				if e.get(addr.X) == e[addr].Args[0] {
					e[x] = e[addr]
					continue
				}
				v = storageRead(e.get(addr.X), e.get(addr.Index))
			case *ssa.Store:
				addr, ok := x.Addr.(*ssa.IndexAddr)
				if !ok || e[addr] == nil || e.get(addr.X) == nil {
					return nil, l.fail(i, "expected checked storage address")
				}
				dst := e.get(addr.X)
				root := storageRoot(dst)
				value := e.get(x.Val)
				if root.Type != owned || value == nil || value.Type != "uint64" {
					return nil, l.fail(i, "indexed write needs live local storage")
				}
				write := &Expr{Op: "store", Type: writtenView, Args: []*Expr{dst, e.get(addr.Index), value}}
				n.Checks = append(n.Checks, write)
				p.locations.checks[write] = l.site(i)
				e.update(root, &Expr{Op: "copyAt", Type: owned, Args: []*Expr{root, dst, write}})
				continue
			case *ssa.BinOp:
				v = l.binary(x, e.get)
			case *ssa.Call:
				fn, ok := x.Call.Value.(*ssa.Builtin)
				if !ok {
					target := x.Call.StaticCallee()
					if target == nil || target == f || b.Parent() != f || len(f.Blocks) != 1 || helper != nil && helper != x {
						return nil, l.fail(i, "unsupported callee")
					}
					inner, inputs, err := l.storageHelper(x, target, e)
					if err != nil {
						return nil, err
					}
					helper = x
					var next *continuation
					if !returnsStorage(b, index, x) {
						// Keep caller bindings in the same version map so a
						// write through a formal refreshes caller aliases too.
						maps.Copy(inputs, e)
						next = &continuation{writes: storageWrites(b.Instrs[index+1:]), resume: func(after storageEnv, result *Expr, d int) (*Node, error) {
							caller := storageEnv{x: result}
							for key := range e {
								if val := after[key]; val != nil {
									caller[key] = val
								}
							}
							return walk(l, prev, b, caller, d, index+1, nil)
						}}
					}
					child, err := walk(inner, nil, inner.f.Blocks[0], inputs, depth+1, 0, next)
					if err != nil {
						return nil, err
					}
					child.Checks = append(n.Checks, child.Checks...)
					return child, nil
				}
				args := x.Call.Args
				if len(args) == 0 {
					return nil, l.fail(i, "missing slice argument")
				}
				a := e.get(args[0])
				if a == nil {
					return nil, l.fail(i, "expired storage")
				}
				switch fn.Name() {
				case "len", "cap":
					v = &Expr{Op: fn.Name(), Type: "int", Args: []*Expr{a}}
				case "clear":
					// Only clear a prefix of spare capacity immediately
					// before returning its base. No alias survives the write.
					w, ok := args[0].(*ssa.Slice)
					if ret != nil || !ok || a.Op != "window" || !returnsStorage(b, index, w.X) || e.get(w.X) != a.Args[0] ||
						a.Args[0].Op != "extend" || a.Args[0].Type != localView || a.Args[1].Op != "len" || a.Args[1].Args[0] != a.Args[0] {
						return nil, l.fail(i, "expected terminal spare clear")
					}
					e[w.X] = &Expr{Op: "clearSpare", Type: localView, Args: []*Expr{a.Args[0], a}}
					continue
				case "append", "copy":
					root := storageRoot(a)
					if len(args) != 2 || root.Type != owned || e.get(args[1]) == nil {
						return nil, l.fail(i, "write needs live local storage")
					}
					src := e.get(args[1])
					if fn.Name() == "append" {
						v = &Expr{Op: "extend", Type: a.Type, Args: []*Expr{a, src}}
						// When the continuation writes, resolve the backing split
						// before binding the result. Both branches keep the same fuel.
						if header == nil && (storageWrites(b.Instrs[index+1:]) || ret != nil && ret.writes) {
							n.Checks = append(n.Checks, v)
							p.locations.checks[v] = l.site(i)
							return splitAppend(n, e, x, v, func(path storageEnv, guards ...*Expr) (*Node, error) {
								for _, g := range guards {
									p.locations.checks[g] = l.site(i)
								}
								child, err := walk(l, prev, b, path, depth+1, index+1, ret)
								if err == nil {
									child.Checks = append(guards, child.Checks...)
								}
								return child, err
							})
						}
						e.update(root, &Expr{Op: "observe", Type: localView, Args: []*Expr{root, a, v}})
					} else {
						e.update(root, &Expr{Op: "copyAt", Type: owned, Args: []*Expr{root, a, src}})
						v = &Expr{Op: "copied", Type: "int", Args: []*Expr{a, src}}
					}
				default:
					return nil, l.fail(i, "unsupported storage builtin")
				}
			case *ssa.Return:
				if ret != nil {
					result := e.get(x.Results[0])
					if result == nil {
						return nil, l.fail(i, "expired helper result")
					}
					child, err := ret.resume(e, result, depth+1)
					if err != nil {
						return nil, err
					}
					child.Checks = append(n.Checks, child.Checks...)
					return child, nil
				}
				n.Kind = "return"
				n.Values = []*Expr{e.get(x.Results[0])}
				l.p.locations.exits[n] = l.site(i)
				return n, nil
			case *ssa.Jump:
				child, err := walk(l, b, b.Succs[0], e, depth+1, 0, ret)
				if err != nil {
					return nil, err
				}
				child.Checks = append(n.Checks, child.Checks...)
				return child, nil
			case *ssa.If:
				return walkBranch(n, e.get(x.Cond), e, maps.Clone[storageEnv], func(path storageEnv, edge int) (*Node, error) {
					return walk(l, b, b.Succs[edge], path, depth+1, 0, ret)
				})
			default:
				return nil, l.fail(i, "unsupported storage instruction")
			}
			if v == nil || slices.Contains(v.Args, nil) {
				return nil, l.fail(i, "unavailable storage operand")
			}
			e[i.(ssa.Value)] = v
			if _, ok := i.(*ssa.ChangeType); ok {
				continue
			}
			if storageCheckKind(v) != noCheck {
				n.Checks = append(n.Checks, v)
				p.locations.checks[v] = l.site(i)
			}
		}
		return nil, fmt.Errorf("missing storage terminator")
	}
	var err error
	p.Entry, err = walk(&l, nil, f.Blocks[0], maps.Clone(env), 0, 0, nil)
	if err == nil && header != nil {
		if len(phis) == 0 || len(p.Slots) != len(phis) {
			return nil, fmt.Errorf("missing storage loop state")
		}
		for i, x := range phis {
			env[x] = &Expr{Op: "slot", Type: p.Slots[i], ID: i}
		}
		p.Step, err = walk(&l, nil, header, env, 0, 0, nil)
	}
	return p, err
}

// storageHelper binds the concrete call signature to the origin SSA body.
// Keep each actual expression intact: aliases must still share the same
// storage root, and a borrowed argument cannot gain write permission.
func (l *lowering) storageHelper(call *ssa.Call, target *ssa.Function, env storageEnv) (*lowering, storageEnv, error) {
	bound := l.target(target)
	concrete := bound.signature()
	if concrete == nil || concrete.Recv() != nil || bound.fn.Parent() != nil {
		return nil, nil, l.fail(call, "unsupported callee")
	}
	callee := bound.fn
	inner := &lowering{f: callee, p: l.p}
	// The concrete signature checks the call boundary. Specialize the
	// origin body too, including types not visible in the signature.
	if err := inner.specialize(callee.Signature, bound.typeArgs...); err != nil {
		return nil, nil, l.fail(call, "unsupported storage specialization")
	}
	params := concrete.Params()
	if concrete.Results().Len() != 1 || primitive(concrete.Results().At(0).Type()) != borrowed || params.Len() != len(call.Call.Args) {
		return nil, nil, l.fail(call, "unsupported storage helper signature")
	}
	callee.Pkg.Build()
	if len(callee.Blocks) == 0 || len(callee.Params) != params.Len() {
		return nil, nil, l.fail(call, "missing storage helper body")
	}
	inputs := storageEnv{}
	for j, param := range callee.Params {
		arg := env.get(call.Call.Args[j])
		if arg == nil {
			return nil, nil, l.fail(call, "unavailable storage helper argument")
		}
		want := primitive(params.At(j).Type())
		switch want {
		case borrowed:
			if arg.Type != owned && arg.Type != localView && arg.Type != borrowed {
				return nil, nil, l.fail(call, "expected storage slice")
			}
		case "int", "uint64", "bool":
			if arg.Type != want {
				return nil, nil, l.fail(call, "storage helper argument type mismatch")
			}
		default:
			return nil, nil, l.fail(call, "unsupported storage helper argument")
		}
		inputs[param] = arg
	}
	l.p.InlinedStorage = callee.Pkg.Pkg.Path() + "." + callee.Name()
	l.p.TypeArgs = inner.typeArguments(callee.Signature)
	arity := len(bound.typeArgs)
	l.p.StorageTypeArity = &arity
	return inner, inputs, nil
}

// A specialization can retain a named type's package-qualified identity.
// Unqualified type parameters and opaque representations are not wire types.
func storageTypeArgument(name string) bool {
	switch name {
	case borrowed, "uint64", "bool", "int":
		return true
	}
	name = strings.TrimPrefix(name, "[]")
	i := strings.LastIndexByte(name, '.')
	return i > 0 && module.CheckImportPath(name[:i]) == nil && token.IsIdentifier(name[i+1:]) && name[i+1:] != "_"
}

func returnsStorage(b *ssa.BasicBlock, index int, v ssa.Value) bool {
	if index+2 != len(b.Instrs) {
		return false
	}
	ret, ok := b.Instrs[index+1].(*ssa.Return)
	return ok && len(ret.Results) == 1 && ret.Results[0] == v
}

func spareWindow(base, w *Expr) bool {
	// Called only after recursive operand validation and size checks.
	return base.Op == "extend" && base.Type == localView && w.Op == "window" && len(w.Args) == 4 &&
		w.Args[1].Op == "len" && len(w.Args[1].Args) == 1 &&
		checkKey(w.Args[0]) == checkKey(base) && checkKey(w.Args[1].Args[0]) == checkKey(base)
}

func validateStorage(p *Program) error {
	bad := fmt.Errorf("malformed slice storage IR")
	if p.InlinedLoop != "" {
		return bad
	}
	if p.InlinedStorage == "" {
		if len(p.TypeArgs) != 0 || p.StorageTypeArity != nil {
			return bad
		}
	} else {
		sep := strings.LastIndexByte(p.InlinedStorage, '.')
		if p.Step != nil || sep <= 0 || module.CheckImportPath(p.InlinedStorage[:sep]) != nil ||
			!token.IsIdentifier(p.InlinedStorage[sep+1:]) || p.InlinedStorage[sep+1:] == "_" {
			return bad
		}
		if p.StorageTypeArity == nil {
			// Legacy storage helpers always specialized the slice and element.
			if !slices.Equal(p.TypeArgs, []string{borrowed, "uint64"}) {
				return bad
			}
		} else {
			if *p.StorageTypeArity != len(p.TypeArgs) {
				return bad
			}
			for _, arg := range p.TypeArgs {
				if !storageTypeArgument(arg) {
					return bad
				}
			}
		}
	}
	if len(p.Records) != 0 || len(p.Inputs) == 0 || len(p.Inputs) > 128 || !slices.Equal(p.Results, []string{borrowed}) || (p.Step == nil) != (len(p.Slots) == 0) || len(p.Slots) > 128 {
		return bad
	}
	for _, t := range p.Inputs {
		if t != borrowed {
			return bad
		}
	}
	own := false
	for _, t := range p.Slots {
		if t == owned && !own {
			own = true
		} else if t != borrowed {
			return bad
		}
	}
	budget := maxIRSize
	var expr func(*Expr, bool, int) bool
	expr = func(x *Expr, step bool, d int) bool {
		budget--
		if budget < 0 || d > maxIRDepth || x == nil || x.Site != 0 || len(x.Args) > 4 || x.ID < 0 || x.ID != 0 && x.Op != "arg" && x.Op != "slot" || x.Value != "" && x.Op != "const" {
			return false
		}
		var a []string
		for _, y := range x.Args {
			if !expr(y, step, d+1) {
				return false
			}
			a = append(a, y.Type)
		}
		match := func(result string, args ...string) bool { return x.Type == result && slices.Equal(a, args) }
		switch x.Op {
		case "arg":
			return x.ID < len(p.Inputs) && match(borrowed)
		case "clearSpare":
			return match(localView, localView, localView) && spareWindow(x.Args[0], x.Args[1])
		case "slot":
			return step && x.ID < len(p.Slots) && match(p.Slots[x.ID])
		case "const":
			if match("bool") {
				return x.Value == "true" || x.Value == "false"
			}
			if match("uint64") {
				i, err := strconv.ParseUint(x.Value, 10, 64)
				return err == nil && strconv.FormatUint(i, 10) == x.Value
			}
			i, err := strconv.ParseInt(x.Value, 10, p.Bits)
			return err == nil && i >= 0 && strconv.FormatInt(i, 10) == x.Value && match("int")
		case "+":
			return match("int", "int", "int")
		case "==", "<", ">", "!=":
			return match("bool", "int", "int") || match("bool", "uint64", "uint64")
		case "alloc":
			return match(owned, "int", "int")
		}
		for _, t := range []string{owned, borrowed, localView} {
			switch x.Op {
			case "len", "cap":
				if match("int", t) {
					return true
				}
			case "read":
				if match("uint64", t, "int") {
					return true
				}
			case "store":
				if match(writtenView, t, "int", "uint64") {
					return storageRoot(x.Args[0]).Type == owned
				}
			case "head":
				if match("uint64", t) {
					return true
				}
			case "window":
				out := localView
				if t == borrowed {
					out = borrowed
				}
				if match(out, t, "int", "int", "int") {
					return true
				}
			case "extend":
				if match(owned, owned, t) || match(localView, localView, t) && storageRoot(x.Args[0]).Type == owned {
					return true
				}
			case "copied":
				if match("int", owned, t) || match("int", localView, t) {
					return storageRoot(x.Args[0]).Type == owned
				}
			case "copyAt":
				if match(owned, owned, t, writtenView) {
					return checkKey(storageRoot(x.Args[1])) == checkKey(x.Args[0]) && checkKey(x.Args[2].Args[0]) == checkKey(x.Args[1])
				}
				if match(owned, owned, owned, t) || match(owned, owned, localView, t) {
					return checkKey(storageRoot(x.Args[1])) == checkKey(x.Args[0])
				}
			case "observe":
				if match(localView, owned, t, t) {
					dst, extended := x.Args[1], x.Args[2]
					return extended.Op == "extend" && checkKey(extended.Args[0]) == checkKey(dst) && checkKey(storageRoot(dst)) == checkKey(x.Args[0])
				}
			case "refresh":
				if match(localView, t, localView) {
					next := x.Args[0]
					return (next.Op == "copyAt" || next.Op == "observe") && checkKey(next.Args[0]) == checkKey(storageRoot(x.Args[1]))
				}
			}
		}
		return false
	}
	var node func(*Node, bool, int) bool
	node = func(n *Node, step bool, d int) bool {
		budget--
		if n == nil || n.Target != 0 || budget < 0 || d > maxIRDepth || len(n.OnFailure) != 0 || len(n.ReceiverStores) != 0 {
			return false
		}
		for _, x := range n.Checks {
			if !expr(x, step, d+1) {
				return false
			}
		}
		if n.Kind == "branch" {
			return len(n.Values) == 0 && expr(n.Cond, step, d+1) && n.Cond.Type == "bool" && node(n.Yes, step, d+1) && node(n.No, step, d+1)
		}
		if n.Yes != nil || n.No != nil || n.Cond != nil {
			return false
		}
		if n.Kind == "return" {
			return len(n.Values) == 1 && expr(n.Values[0], step, d+1) && slices.Contains([]string{owned, borrowed, localView}, n.Values[0].Type)
		}
		if n.Kind != "next" || p.Step == nil || len(n.Values) != len(p.Slots) {
			return false
		}
		for i, x := range n.Values {
			if !expr(x, step, d+1) || x.Type != p.Slots[i] {
				return false
			}
		}
		return true
	}
	if !node(p.Entry, false, 0) || p.Step != nil && !node(p.Step, true, 0) || !storageChecked(p.Entry) || p.Step != nil && !storageChecked(p.Step) {
		return bad
	}
	return nil
}

// Safety follows a path through immutable snapshots. A guard for a
// subexpression must precede any use, including uses in later guards.
func storageChecked(root *Node) bool {
	return make(checkedExpressions).path(root, func(e *Expr) bool {
		return storageCheckKind(e) != noCheck
	}) == nil
}
