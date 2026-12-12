package loop

import "github.com/nickethier/vergo/internal/transition"

// Typed lowers a search loop into the shared, typed transition format.
// The source IR retains call boundaries for the compositional proof.
// Expand a pure midpoint call here only after validating its two operands.
func Typed(p *Program) (*transition.Program, error) {
	if err := Validate(p); err != nil {
		return nil, err
	}
	out := &transition.Program{Version: 1, Package: p.Package, Function: p.Function, Bits: p.Bits, Inputs: []string{"[]uint64", "uint64"}, Result: "int"}
	xs := &transition.Expr{Kind: "arg", Type: "[]uint64"}
	var expr func(*Expr) *transition.Expr
	cache := make(map[*Expr]*transition.Expr)
	expr = func(e *Expr) *transition.Expr {
		if e == nil {
			return nil
		}
		if c := cache[e]; c != nil {
			return c
		}
		if e.Kind == "midpoint" {
			return expr(p.Helper.Body)
		}
		t := &transition.Expr{Kind: e.Kind, Type: e.Type, Value: e.Value, Pos: e.Pos}
		cache[e] = t
		switch e.Kind {
		case "lo", "hi":
			t.Kind = "slot"
			if e.Kind == "hi" {
				t.Index = 1
			}
		case "len":
			t.X = xs
		case "read":
			t.X, t.Y = xs, expr(e.X)
		case "key":
			t.Kind, t.Index = "arg", 1
		default:
			t.X, t.Y = expr(e.X), expr(e.Y)
		}
		return t
	}
	var node func(*Node) *transition.Node
	node = func(n *Node) *transition.Node {
		t := &transition.Node{Kind: n.Kind}
		switch n.Kind {
		case "branch":
			t.Cond, t.Yes, t.No = expr(n.Cond), node(n.Yes), node(n.No)
		case "next":
			t.Values = []*transition.Expr{expr(n.A), expr(n.B)}
		case "return":
			t.Values = []*transition.Expr{expr(n.A)}
		}
		return t
	}
	for _, init := range p.Init {
		out.Slots = append(out.Slots, transition.Slot{Type: init.Type, Init: expr(init)})
	}
	out.Step = node(p.Step)
	if err := transition.Validate(out); err != nil {
		return nil, err
	}
	return out, nil
}
