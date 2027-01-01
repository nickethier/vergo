package leanengine

import (
	"context"
	"fmt"
	"strings"

	certfmt "github.com/nickethier/vergo/internal/certificate/format"
	"github.com/nickethier/vergo/internal/logic"
)

// Each have adds a nested expression to Lean's elaborator. Bound depth as
// well as bytes, even for a derivation with very short node expressions.
const maxReplaySteps = 256

// renderReplay consumes only steps validated against o by decodeReplay.
// Give each step a type and a name so Lean checks every intermediate fact
// and shared premises cost a reference instead of a copy of their proof.
func renderReplay(ctx context.Context, o *logic.Obligation, steps []replayStep) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}
	if len(steps) == 0 {
		return "", ErrReplay
	}
	if len(steps) > maxReplaySteps {
		return "", logic.ErrLimit
	}
	s := o.Spec()
	target, parts, err := renderTarget(s)
	if err != nil {
		return "", err
	}
	var out strings.Builder
	out.WriteString(target)
	out.WriteByte('\t')
	if len(s.Inputs)+len(s.Assumptions) > 0 {
		out.WriteString("fun")
		for i := range s.Inputs {
			fmt.Fprintf(&out, " x%d", i)
		}
		for i := range s.Assumptions {
			fmt.Fprintf(&out, " h%d", i)
		}
		out.WriteString(" => ")
	}
	for i, step := range steps {
		if err := ctx.Err(); err != nil {
			return "", err
		}
		right := "Bool.true"
		if !step.Holds {
			right = parts[step.Right]
		}
		fmt.Fprintf(&out, "have p%d : Eq %s %s := ", i, parts[step.Left], right)
		switch step.Tag {
		case certfmt.Assume:
			fmt.Fprintf(&out, "h%d", step.A)
		case certfmt.Refl:
			fmt.Fprintf(&out, "Eq.refl %s", parts[step.A])
		case certfmt.Symm:
			fmt.Fprintf(&out, "Eq.symm p%d", step.A)
		case certfmt.Trans:
			fmt.Fprintf(&out, "Eq.trans p%d p%d", step.A, step.B)
		case certfmt.DoubleNot:
			fmt.Fprintf(&out, "Bool.not_not %s", parts[step.Right])
		case certfmt.Cancel:
			y := s.Nodes[step.A].Args[1]
			fmt.Fprintf(&out, "BitVec.add_sub_cancel %s %s", parts[step.Right], parts[y])
		case certfmt.Identity:
			n := s.Nodes[step.A]
			lemma := "BitVec.add_zero"
			if n.Op == logic.Sub {
				lemma = "BitVec.sub_zero"
			} else if n.Args[0] != step.Right {
				lemma = "BitVec.zero_add"
			}
			fmt.Fprintf(&out, "%s %s", lemma, right)
		case certfmt.Fold:
			out.WriteString("Eq.refl _")
		case certfmt.HypEq:
			fmt.Fprintf(&out, "eq_of_beq h%d", step.A)
		case certfmt.Congr:
			x, y := s.Nodes[step.A], s.Nodes[step.B]
			var args [3]string
			for k, j := range x.Args {
				args[k] = parts[j]
				if j != y.Args[k] {
					args[k] = "z"
				}
			}
			fmt.Fprintf(&out, "congrArg (fun z => %s) p%d", applyOp(s, x, args[:len(x.Args)]), i-1)
		case certfmt.EqTrue:
			fmt.Fprintf(&out, "beq_of_eq p%d", step.B)
		default:
			return "", ErrReplay
		}
		out.WriteString("; ")
		if out.Len() > maxText {
			return "", logic.ErrLimit
		}
	}
	fmt.Fprintf(&out, "p%d", len(steps)-1)
	if out.Len() > maxText {
		return "", logic.ErrLimit
	}
	return out.String(), nil
}
