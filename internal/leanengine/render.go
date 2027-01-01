package leanengine

import (
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/logic"
)

const maxText = 1 << 18

// Format identifies the generated proposition and fixed proof script.
const Format = "lean.scalar.v1"
const script = "by intros; first | assumption | (simp_all [BitVec.add_sub_cancel, Bool.cond_eq_ite, BitVec.ule, BitVec.ult] <;> (try split) <;> omega)"

var ops = [...]string{
	logic.Add: "BitVec.add", logic.Sub: "BitVec.sub", logic.Mul: "BitVec.mul",
	logic.Lt: "BitVec.ult", logic.Le: "BitVec.ule", logic.Eq: "BEq.beq",
	logic.Not: "Bool.not", logic.And: "Bool.and", logic.Or: "Bool.or", logic.Ite: "cond",
	logic.BitAnd: "BitVec.and", logic.BitOr: "BitVec.or", logic.BitXor: "BitVec.xor", logic.BitNot: "BitVec.not",
}

func leanSort(t logic.Sort) string {
	if t == logic.Bool {
		return "Bool"
	}
	return fmt.Sprintf("BitVec %d", t.Bits())
}

func render(o *logic.Obligation) (string, error) {
	target, _, err := renderTarget(o.Spec())
	if err != nil {
		return "", err
	}
	return target + "\t" + script, nil
}

// Independent search and replay use the same proposition. Return the
// rendering of each canonical node for typing intermediate replay facts.
// No source names, request metadata or candidate strings enter Lean's parser.
func renderTarget(s logic.Spec) (string, []string, error) {
	if len(s.Inputs) > 128 || len(s.Assumptions) > 128 || len(s.Nodes) > 4096 {
		return "", nil, logic.ErrLimit
	}
	var out strings.Builder
	if len(s.Inputs) > 0 {
		out.WriteString("∀")
		for i, t := range s.Inputs {
			fmt.Fprintf(&out, " (x%d : %s)", i, leanSort(t))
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
				parts[i] = fmt.Sprintf("(BitVec.ofNat %d %d)", n.Sort.Bits(), n.Value)
			}
		default:
			var args [3]string
			for k, j := range n.Args {
				args[k] = parts[j]
			}
			parts[i] = applyOp(s, n, args[:len(n.Args)])
		}
		budget -= len(parts[i])
		if budget < 0 {
			return "", nil, logic.ErrLimit
		}
	}
	for _, i := range s.Assumptions {
		fmt.Fprintf(&out, "Eq %s Bool.true → ", parts[i])
		if out.Len() > maxText {
			return "", nil, logic.ErrLimit
		}
	}
	fmt.Fprintf(&out, "Eq %s Bool.true", parts[s.Conclusion])
	if out.Len() > maxText {
		return "", nil, logic.ErrLimit
	}
	return out.String(), parts, nil
}

// applyOp takes already rendered operands so congruence can substitute
// a bound variable at exactly one position in the same application.
func applyOp(s logic.Spec, n logic.Node, args []string) string {
	source := s.Nodes[n.Args[0]].Sort
	switch n.Op {
	case logic.Convert:
		fn := "BitVec.zeroExtend"
		if source.Signed() && n.Sort.Bits() > source.Bits() {
			fn = "BitVec.signExtend"
		}
		return fmt.Sprintf("(%s %d %s)", fn, n.Sort.Bits(), args[0])
	case logic.BitClear:
		return "(BitVec.and " + args[0] + " (BitVec.not " + args[1] + "))"
	case logic.Shl, logic.Shr:
		fn := "BitVec.shiftLeft"
		if n.Op == logic.Shr {
			fn = "BitVec.ushiftRight"
			if source.Signed() {
				fn = "BitVec.sshiftRight"
			}
		}
		// Counts at or above the word width have the same result. Saturate
		// before reduction so even a MaxUint64 shift has bounded cost.
		return fmt.Sprintf("(%s %s (Nat.min %d (BitVec.toNat %s)))", fn, args[0], source.Bits(), args[1])
	}
	op := ops[n.Op]
	if source.Signed() {
		switch n.Op {
		case logic.Lt:
			op = "BitVec.slt"
		case logic.Le:
			op = "BitVec.sle"
		}
	}
	return "(" + op + " " + strings.Join(args, " ") + ")"
}
