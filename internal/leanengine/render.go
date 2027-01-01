package leanengine

import (
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/logic"
)

const format = "lean.scalar.v1"
const script = "by intros; first | assumption | (simp_all [BitVec.add_sub_cancel, Bool.cond_eq_ite, BitVec.ule, BitVec.ult] <;> (try split) <;> omega)"

var sorts = [...]string{logic.Bool: "Bool", logic.BV8: "BitVec 8", logic.BV64: "BitVec 64"}
var ops = [...]string{logic.Add: "BitVec.add", logic.Sub: "BitVec.sub", logic.Lt: "BitVec.ult", logic.Le: "BitVec.ule", logic.Eq: "BEq.beq", logic.Not: "Bool.not", logic.Ite: "cond"}

// Render only immutable, validated L1 nodes. No source names, request
// metadata, or candidate-supplied strings enter Lean's parser.
func render(o *logic.Obligation) (string, error) {
	const maxText = 1 << 18
	s := o.Spec()
	if len(s.Inputs) > 128 || len(s.Assumptions) > 128 || len(s.Nodes) > 4096 {
		return "", logic.ErrLimit
	}
	var out strings.Builder
	if len(s.Inputs) > 0 {
		out.WriteString("∀")
		for i, t := range s.Inputs {
			fmt.Fprintf(&out, " (x%d : %s)", i, sorts[t])
		}
		out.WriteString(", ")
	}
	parts := make([]string, len(s.Nodes))
	budget := maxText
	for i, n := range s.Nodes {
		switch n.Op {
		case logic.Arg:
			parts[i] = fmt.Sprintf("x%d", n.Value)
		case logic.Const:
			if n.Sort == logic.Bool {
				parts[i] = fmt.Sprintf("Bool.%t", n.Value == 1)
			} else {
				parts[i] = fmt.Sprintf("(BitVec.ofNat %d %d)", map[logic.Sort]int{logic.BV8: 8, logic.BV64: 64}[n.Sort], n.Value)
			}
		default:
			var b strings.Builder
			b.WriteString("(" + ops[n.Op])
			for _, j := range n.Args {
				b.WriteByte(' ')
				b.WriteString(parts[j])
			}
			b.WriteByte(')')
			parts[i] = b.String()
		}
		budget -= len(parts[i])
		if budget < 0 {
			return "", logic.ErrLimit
		}
	}
	for _, i := range s.Assumptions {
		fmt.Fprintf(&out, "Eq %s Bool.true → ", parts[i])
		if out.Len() > maxText {
			return "", logic.ErrLimit
		}
	}
	fmt.Fprintf(&out, "Eq %s Bool.true", parts[s.Conclusion])
	if out.Len() > maxText {
		return "", logic.ErrLimit
	}
	return out.String() + "\t" + script, nil
}
