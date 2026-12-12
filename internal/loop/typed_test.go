package loop

import (
	"github.com/nickethier/vergo/internal/transition"
	"reflect"
	"testing"
)

func TestTypedSearch(t *testing.T) {
	var reference *transition.Node
	for _, fn := range []string{"LowerBound", "LowerBoundHelper"} {
		p, err := Load(".", "../../examples/search", fn)
		if err != nil {
			t.Fatal(err)
		}
		ir, err := Typed(p)
		if err != nil {
			t.Fatal(err)
		}
		if len(ir.Slots) != 2 || ir.Slots[0].Init.Value != "0" || ir.Slots[1].Init.Kind != "len" || ir.Step.Yes.Cond.X.Kind != "read" {
			t.Fatal("lost input or initialization")
		}
		var strip func(*transition.Expr)
		strip = func(e *transition.Expr) {
			if e != nil {
				e.Pos = ""
				strip(e.X)
				strip(e.Y)
			}
		}
		var visit func(*transition.Node)
		visit = func(n *transition.Node) {
			if n != nil {
				strip(n.Cond)
				for _, v := range n.Values {
					strip(v)
				}
				visit(n.Yes)
				visit(n.No)
			}
		}
		visit(ir.Step)
		if reference != nil && !reflect.DeepEqual(reference, ir.Step) {
			t.Fatal("expanded helper differs from inline computation")
		}
		reference = ir.Step
	}
}
