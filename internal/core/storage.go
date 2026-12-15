package core

import (
	"fmt"
	"go/constant"
	"go/types"
	"maps"
	"slices"
	"strconv"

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

// A single live allocation permits arbitrarily overlapping sources while
// keeping every visible write local. Retire old views at a write, including
// append (which might reuse the old storage).
type storageEnv map[ssa.Value]*Expr

func (env storageEnv) retire() {
	for k, e := range env {
		if e != nil && (e.Type == owned || e.Type == localView) {
			delete(env, k)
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
	p := &Program{Version: 5, Function: f.Name(), Package: f.Pkg.Pkg.Path(), Bits: bits, Results: []string{borrowed}}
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
	budget := maxIRSize
	var walk func(*ssa.BasicBlock, *ssa.BasicBlock, storageEnv, int) (*Node, error)
	walk = func(prev, b *ssa.BasicBlock, e storageEnv, depth int) (*Node, error) {
		budget -= len(b.Instrs)
		if depth > maxIRDepth || budget < 0 {
			return nil, fmt.Errorf("storage graph too large")
		}
		n := &Node{}
		edge := slices.Index(b.Preds, prev)
		if b == header && prev != nil {
			n.Kind = "next"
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
		for _, i := range b.Instrs {
			var v *Expr
			switch x := i.(type) {
			case *ssa.Phi:
				if b != header {
					return nil, l.fail(i, "storage join outside loop")
				}
				continue
			case *ssa.ChangeType:
				if primitive(x.Type()) != borrowed || primitive(x.X.Type()) != borrowed {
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
				v = &Expr{Op: x.Op.String(), Type: primitive(x.Type()), Args: []*Expr{e.get(x.X), e.get(x.Y)}}
			case *ssa.Call:
				fn, ok := x.Call.Value.(*ssa.Builtin)
				if !ok {
					return nil, l.fail(i, "unsupported callee")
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
				case "append":
					if len(args) != 2 || a.Type != owned {
						return nil, l.fail(i, "append needs local storage")
					}
					v = &Expr{Op: "extend", Type: owned, Args: []*Expr{a, e.get(args[1])}}
					e.retire()
				case "copy":
					if len(*x.Referrers()) != 0 {
						return nil, l.fail(i, "copy count escapes")
					}
					dst := args[0]
					if a.Op == "window" {
						window, ok := dst.(*ssa.Slice)
						if !ok {
							return nil, l.fail(i, "expected direct destination window")
						}
						dst = window.X
					}
					root := e.get(dst)
					if root == nil || root.Type != owned || e.get(args[1]) == nil {
						return nil, l.fail(i, "copy needs local storage")
					}
					v = &Expr{Op: "copyAt", Type: owned, Args: []*Expr{root, a, e.get(args[1])}}
					e.retire()
					e[dst] = v
					continue
				default:
					return nil, l.fail(i, "unsupported storage builtin")
				}
			case *ssa.Return:
				n.Kind = "return"
				n.Values = []*Expr{e.get(x.Results[0])}
				l.p.locations.exits[n] = l.site(i)
				return n, nil
			case *ssa.Jump:
				child, err := walk(b, b.Succs[0], e, depth+1)
				if err != nil {
					return nil, err
				}
				child.Checks = append(n.Checks, child.Checks...)
				return child, nil
			case *ssa.If:
				n.Kind = "branch"
				n.Cond = e.get(x.Cond)
				var err error
				n.Yes, err = walk(b, b.Succs[0], maps.Clone(e), depth+1)
				if err != nil {
					return nil, err
				}
				n.No, err = walk(b, b.Succs[1], e, depth+1)
				return n, err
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
			switch v.Op {
			case "alloc", "window", "head", "extend", "+":
				n.Checks = append(n.Checks, v)
				p.locations.checks[v] = l.site(i)
			}
		}
		return nil, fmt.Errorf("missing storage terminator")
	}
	var err error
	p.Entry, err = walk(nil, f.Blocks[0], maps.Clone(env), 0)
	if err == nil && header != nil {
		if len(phis) == 0 || len(p.Slots) != len(phis) {
			return nil, fmt.Errorf("missing storage loop state")
		}
		for i, x := range phis {
			env[x] = &Expr{Op: "slot", Type: p.Slots[i], ID: i}
		}
		p.Step, err = walk(nil, header, env, 0)
	}
	return p, err
}

func validateStorage(p *Program) error {
	bad := fmt.Errorf("malformed slice storage IR")
	if p.Bits != 32 && p.Bits != 64 || p.Writable || p.WritableReceiver || p.ReadOnlyReceiver || p.Recursive || len(p.Callees)+len(p.Records)+len(p.ReceiverStores) != 0 || len(p.Inputs) == 0 || len(p.Inputs) > 128 || !slices.Equal(p.Results, []string{borrowed}) || (p.Step == nil) != (len(p.Slots) == 0) || len(p.Slots) > 128 {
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
				if match(owned, owned, t) {
					return true
				}
			case "copyAt":
				if match(owned, owned, owned, t) || match(owned, owned, localView, t) {
					dst := x.Args[1]
					if dst.Type == localView {
						dst = dst.Args[0]
					}
					return checkKey(dst) == checkKey(x.Args[0])
				}
			}
		}
		return false
	}
	var node func(*Node, bool, int) bool
	node = func(n *Node, step bool, d int) bool {
		budget--
		if n == nil || budget < 0 || d > maxIRDepth || len(n.ReceiverStores) != 0 {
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
	checked := checkedExpressions{}
	partial := func(x *Expr) bool {
		switch x.Op {
		case "alloc", "window", "extend", "head", "+":
			return true
		}
		return false
	}
	var ready func(*Expr) bool
	ready = func(x *Expr) bool {
		if partial(x) {
			return checked[checkKey(x)] > 0
		}
		for _, a := range x.Args {
			if !ready(a) {
				return false
			}
		}
		return true
	}
	var walk func(*Node) bool
	walk = func(n *Node) bool {
		for _, x := range n.Checks {
			if !partial(x) {
				return false
			}
			for _, a := range x.Args {
				if !ready(a) {
					return false
				}
			}
			defer checked.record(x)()
		}
		if n.Kind == "branch" {
			return ready(n.Cond) && walk(n.Yes) && walk(n.No)
		}
		for _, x := range n.Values {
			if !ready(x) {
				return false
			}
		}
		return true
	}
	return walk(root)
}
