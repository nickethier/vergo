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
	borrowed  = "[]uint64"
	owned     = "owned64"
	localView = "window64"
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

// Local windows share one writable root. An append may split the allocation,
// so previous aliases become read-only observers until the next write.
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
			delete(env, k)
		case e == root:
			env[k] = next
		default:
			env[k] = &Expr{Op: "refresh", Type: localView, Args: []*Expr{next, e}}
		}
	}
}

func (env storageEnv) get(x ssa.Value) *Expr {
	if c, ok := x.(*ssa.Const); ok && c.Value != nil && c.Value.Kind() == constant.Int && primitive(c.Type()) == "int" {
		return &Expr{Op: "const", Type: "int", Value: c.Value.ExactString()}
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
	var work expansionWork
	var walk func(*lowering, *ssa.BasicBlock, *ssa.BasicBlock, storageEnv, int) (*Node, error)
	walk = func(l *lowering, prev, b *ssa.BasicBlock, e storageEnv, depth int) (*Node, error) {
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
		for index, i := range b.Instrs {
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
				c, ok := x.Index.(*ssa.Const)
				if !ok || c.Value == nil || c.Value.ExactString() != "0" {
					return nil, l.fail(i, "expected head index")
				}
				v = &Expr{Op: "head", Type: "uint64", Args: []*Expr{e.get(x.X)}}
			case *ssa.UnOp:
				if x.Op.String() != "*" {
					return nil, l.fail(i, "unsupported unary operation")
				}
				if _, ok := x.X.(*ssa.IndexAddr); !ok {
					return nil, l.fail(i, "expected indexed load")
				}
				// Capture at load, rejecting an intervening write.
				if e.get(x.X) == nil || e.get(x.X.(*ssa.IndexAddr).X) != e.get(x.X).Args[0] {
					return nil, l.fail(i, "expired address")
				}
				v = e.get(x.X)
			case *ssa.BinOp:
				v = l.binary(x, e.get)
			case *ssa.Call:
				fn, ok := x.Call.Value.(*ssa.Builtin)
				if !ok {
					// A direct tail call transfers the private root. No caller
					// alias can be read after the helper mutates it.
					target := x.Call.StaticCallee()
					if target == nil || b.Parent() != f || len(f.Blocks) != 1 || !returnsStorage(b, index, x) {
						return nil, l.fail(i, "unsupported callee")
					}
					inner, inputs, err := l.storageHelper(x, target, e)
					if err != nil {
						return nil, err
					}
					child, err := walk(inner, nil, inner.f.Blocks[0], inputs, depth+1)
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
					if !ok || a.Op != "window" || !returnsStorage(b, index, w.X) || e.get(w.X) != a.Args[0] ||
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
						e.update(root, &Expr{Op: "observe", Type: localView, Args: []*Expr{root, a, v}})
					} else {
						e.update(root, &Expr{Op: "copyAt", Type: owned, Args: []*Expr{root, a, src}})
						v = &Expr{Op: "copied", Type: "int", Args: []*Expr{a, src}}
					}
				default:
					return nil, l.fail(i, "unsupported storage builtin")
				}
			case *ssa.Return:
				n.Kind = "return"
				n.Values = []*Expr{e.get(x.Results[0])}
				l.p.locations.exits[n] = l.site(i)
				return n, nil
			case *ssa.Jump:
				child, err := walk(l, b, b.Succs[0], e, depth+1)
				if err != nil {
					return nil, err
				}
				child.Checks = append(n.Checks, child.Checks...)
				return child, nil
			case *ssa.If:
				return walkBranch(n, e.get(x.Cond), e, maps.Clone[storageEnv], func(path storageEnv, edge int) (*Node, error) {
					return walk(l, b, b.Succs[edge], path, depth+1)
				})
			default:
				return nil, l.fail(i, "unsupported storage instruction")
			}
			if v == nil || slices.Contains(v.Args, nil) {
				return nil, l.fail(i, "unavailable storage operand")
			}
			e[i.(ssa.Value)] = v
			switch i.(type) {
			case *ssa.ChangeType, *ssa.UnOp:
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
	p.Entry, err = walk(&l, nil, f.Blocks[0], maps.Clone(env), 0)
	if err == nil && header != nil {
		if len(phis) == 0 || len(p.Slots) != len(phis) {
			return nil, fmt.Errorf("missing storage loop state")
		}
		for i, x := range phis {
			env[x] = &Expr{Op: "slot", Type: p.Slots[i], ID: i}
		}
		p.Step, err = walk(&l, nil, header, env, 0)
	}
	return p, err
}

// storageHelper binds one concrete slice and two nonnegative int
// expressions to the original SSA parameters of a generic helper.
func (l *lowering) storageHelper(call *ssa.Call, target *ssa.Function, env storageEnv) (*lowering, storageEnv, error) {
	callee, args := l.instance(target)
	inner := &lowering{f: callee, p: l.p}
	sig := callee.Signature
	if callee.Pkg == nil || callee.Parent() != nil || sig.Recv() != nil || sig.Variadic() ||
		len(args) == 0 || inner.specialize(sig, args...) != nil {
		return nil, nil, l.fail(call, "unsupported callee")
	}
	concrete := inner.specialized
	params := concrete.Params()
	if params.Len() != 3 || primitive(params.At(0).Type()) != borrowed ||
		primitive(params.At(1).Type()) != "int" || primitive(params.At(2).Type()) != "int" ||
		concrete.Results().Len() != 1 || primitive(concrete.Results().At(0).Type()) != borrowed {
		return nil, nil, l.fail(call, "unsupported callee")
	}
	callee.Pkg.Build()
	if len(callee.Blocks) == 0 {
		return nil, nil, l.fail(call, "missing storage helper body")
	}
	inputs := storageEnv{}
	for j, param := range callee.Params {
		arg := env.get(call.Call.Args[j])
		if arg == nil || j == 0 && arg.Type != owned || j > 0 && arg.Type != "int" {
			return nil, nil, l.fail(call, "expected private storage and two bounds")
		}
		inputs[param] = arg
	}
	l.p.InlinedStorage = callee.Pkg.Pkg.Path() + "." + callee.Name()
	l.p.TypeArgs = inner.typeArguments(sig)
	return inner, inputs, nil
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
		if len(p.TypeArgs) != 0 {
			return bad
		}
	} else {
		sep := strings.LastIndexByte(p.InlinedStorage, '.')
		if p.Step != nil || sep <= 0 || module.CheckImportPath(p.InlinedStorage[:sep]) != nil ||
			!token.IsIdentifier(p.InlinedStorage[sep+1:]) || p.InlinedStorage[sep+1:] == "_" ||
			!slices.Equal(p.TypeArgs, []string{borrowed, "uint64"}) {
			return bad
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
