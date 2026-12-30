package core

import "golang.org/x/tools/go/ssa"

// strings.Compare ends in internal/bytealg.CompareString, which is assembly on
// most platforms. Its model is the documented result, -1, 0 or 1 in the order of
// the operators < and ==. A named assumption, compareTrust, says so.
// The target strings-compare in stdlib proves it for the plain Go version.
func isTextCompare(f *ssa.Function) bool {
	return f.Pkg != nil && f.Pkg.Pkg.Path() == "internal/bytealg" && f.Pkg.Func("CompareString") == f
}

func (g *graph) compareTexts(f *ssa.Function) *Program {
	p := &Program{Version: wireVersion(valueIR), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: f.Name(),
		Inputs: []string{"string", "string"}, Results: []string{"int"}, Erased: erasedCompare}
	a, b := &Expr{Op: "arg", Type: "string"}, &Expr{Op: "arg", Type: "string", ID: 1}
	result := func(n string) *Node {
		return &Node{Kind: "return", Values: []*Expr{{Op: "const", Type: "int", Value: n}}}
	}
	less := func(a, b *Expr) *Expr { return &Expr{Op: "<", Type: "bool", Args: []*Expr{a, b}} }
	p.Entry = &Node{Kind: "branch", Cond: less(a, b), Yes: result("-1"), No: &Node{Kind: "branch", Cond: less(b, a), Yes: result("1"), No: result("0")}}
	return p
}
