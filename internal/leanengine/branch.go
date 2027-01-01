package leanengine

import (
	"context"
	"encoding/binary"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/branch"
	"github.com/nickethier/vergo/internal/logic"
)

type branchFact struct {
	node     logic.Node
	positive bool
}

// renderBranch decodes a fresh copy of the derivation independently of
// the Go checker. Each casesOn motive changes just one occurrence. Lean
// checks the exact path assumption and the named premise at each leaf.
func renderBranch(ctx context.Context, o *logic.Obligation, payload []byte) (string, error) {
	if err := ctx.Err(); err != nil {
		return "", err
	}
	if o == nil || len(payload) == 0 || len(payload)%branch.Record != 0 {
		return "", ErrReplay
	}
	if len(payload) > branch.MaxSteps*branch.Record {
		return "", logic.ErrLimit
	}
	s := o.Spec()
	if len(s.Nodes) == 0 {
		return "", ErrReplay
	}
	target, parts, err := renderTarget(s)
	if err != nil {
		return "", err
	}
	var intro, lemmas strings.Builder
	var path []branchFact
	if len(s.Assumptions)+len(s.Inputs) > 0 {
		intro.WriteString("fun")
		for i := range s.Inputs {
			fmt.Fprintf(&intro, " x%d", i)
		}
		for i, h := range s.Assumptions {
			fmt.Fprintf(&intro, " h%d", i)
			path = append(path, branchFact{s.Nodes[h], true})
		}
		intro.WriteString(" => ")
	}
	var visit func(uint32, logic.Node, []branchFact, int) (string, error)
	visit = func(root uint32, g logic.Node, scope []branchFact, depth int) (string, error) {
		if err := ctx.Err(); err != nil {
			return "", err
		}
		if depth > branch.MaxDepth {
			return "", logic.ErrLimit
		}
		if len(payload) < branch.Record {
			return "", ErrReplay
		}
		op, i := payload[0], binary.BigEndian.Uint32(payload[1:])
		payload = payload[branch.Record:]
		id, k, ok := branch.SplitAt(s, root, g)
		if !ok {
			return branchLeaf(s, parts, g, scope, op, i, &lemmas)
		}
		if op != branch.Split || id != i {
			return "", ErrReplay
		}
		n := s.Nodes[i]
		guard := parts[n.Args[0]]
		motive := fmt.Sprintf("(cond z %s %s)", parts[n.Args[1]], parts[n.Args[2]])
		if k >= 0 {
			args := []string{parts[g.Args[0]], parts[g.Args[1]]}
			args[k] = motive
			motive = applyOp(s, g, args)
		}
		var arms [2]string
		for j, a := range n.Args[1:] {
			r, next := branch.Child(s, g, k, a)
			arm, err := visit(r, next, append(scope, branchFact{s.Nodes[n.Args[0]], j == 0}), depth+1)
			if err != nil {
				return "", err
			}
			arms[j] = arm
		}
		result := fmt.Sprintf("Bool.casesOn (motive := fun z => Eq %s z → Eq %s true) %s (fun h%d => %s) (fun h%d => %s) rfl", guard, motive, guard, len(scope), arms[1], len(scope), arms[0])
		if len(result) > maxText {
			return "", logic.ErrLimit
		}
		return result, nil
	}
	term, err := visit(s.Conclusion, s.Nodes[s.Conclusion], path, 0)
	if err != nil {
		return "", err
	}
	if len(payload) != 0 {
		return "", ErrReplay
	}
	if len(target)+1+lemmas.Len()+intro.Len()+len(term) > maxText {
		return "", logic.ErrLimit
	}
	return target + "\t" + lemmas.String() + intro.String() + term, nil
}

func branchLeaf(s logic.Spec, parts []string, g logic.Node, scope []branchFact, op byte, i uint32, lemmas *strings.Builder) (string, error) {
	switch op {
	case branch.Truth:
		if i == 0 && g.Op == logic.Const && g.Value == 1 {
			return "rfl", nil
		}
	case branch.Reflexive:
		if i == 0 && (g.Op == logic.Le || g.Op == logic.Eq) && g.Args[0] == g.Args[1] {
			x := parts[g.Args[0]]
			if g.Op == logic.Eq {
				return "beq_self_eq_true " + x, nil
			}
			if s.Nodes[g.Args[0]].Sort.Signed() {
				return "decide_eq_true (Int.le_refl (BitVec.toInt " + x + "))", nil
			}
			return "decide_eq_true (Nat.le_refl (BitVec.toNat " + x + "))", nil
		}
	case branch.Known, branch.Order, branch.NoWrap:
		if i >= uint32(len(scope)) {
			return "", ErrReplay
		}
		h := scope[i]
		p := h.node
		if op == branch.Known {
			if h.positive && g.Op == p.Op && g.Value == p.Value && slices.Equal(g.Args, p.Args) {
				return fmt.Sprintf("h%d", i), nil
			}
			return "", ErrReplay
		}
		if (g.Op != logic.Lt && g.Op != logic.Le) || (p.Op != logic.Lt && p.Op != logic.Le) {
			return "", ErrReplay
		}
		x, y := g.Args[0], g.Args[1]
		a, b := p.Args[0], p.Args[1]
		sort := s.Nodes[x].Sort
		if !h.positive {
			a, b = b, a
		}
		strict := (p.Op == logic.Lt) == h.positive
		if op == branch.Order {
			if a != x || b != y || (!strict && g.Op == logic.Lt) || h.positive && p.Op == g.Op {
				return "", ErrReplay
			}
			typ := "Nat"
			if sort.Signed() {
				typ = "Int"
			}
			fact := fmt.Sprintf("(of_decide_eq_true h%d)", i)
			if !h.positive {
				invert := "le_of_not_gt"
				if strict {
					invert = "lt_of_not_ge"
				}
				fact = fmt.Sprintf("(%s.%s (of_decide_eq_false h%d))", typ, invert, i)
			}
			if strict && g.Op == logic.Le {
				fact = "(" + typ + ".le_of_lt " + fact + ")"
			}
			return "decide_eq_true " + fact, nil
		}
		if strict || sort.Signed() || g.Op != logic.Le || s.Nodes[b].Op != logic.Sub || s.Nodes[y].Op != logic.Add {
			return "", ErrReplay
		}
		diff, sum := s.Nodes[b], s.Nodes[y]
		max := s.Nodes[diff.Args[0]]
		width := sort.Bits()
		if diff.Args[1] != x || sum.Args[0] != x || sum.Args[1] != a || max.Op != logic.Const || max.Value != uint64(1)<<width-1 {
			return "", ErrReplay
		}
		// Generate a closed lemma *before* introducing any goal assumptions.
		// Its only premise is the no-wrap guard selected by this record.
		if lemmas.Len() == 0 {
			lemmas.WriteString("have nw : ∀ {w : Nat} (a b : BitVec w), b.toNat ≤ (BitVec.allOnes w - a).toNat → Eq (BitVec.ule a (BitVec.add a b)) true := " +
				"(by intro w a b h; rw [BitVec.allOnes_sub_eq_not, BitVec.toNat_not] at h; " +
				"have bound := (Nat.le_sub_iff_add_le' (Nat.le_sub_one_of_lt a.isLt)).mp h; " +
				"apply decide_eq_true; change a.toNat ≤ (a + b).toNat; " +
				"rw [BitVec.toNat_add_of_lt (Nat.lt_of_le_of_lt bound (Nat.sub_one_lt_of_lt a.isLt))]; " +
				"exact Nat.le_add_right _ _); ")
		}
		premise := fmt.Sprintf("(of_decide_eq_true h%d)", i)
		if !h.positive {
			premise = fmt.Sprintf("(Nat.le_of_not_gt (of_decide_eq_false h%d))", i)
		}
		return fmt.Sprintf("nw %s %s %s", parts[x], parts[a], premise), nil
	}
	return "", ErrReplay
}
