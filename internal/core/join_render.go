package core

import (
	"fmt"
	"slices"
	"strings"
)

// Each emitter defines each block once. Its local translation lemma uses
// only direct successors, keeping the proof and the program the same size.
func (v *view) renderBlocks(quoted bool) string {
	var out strings.Builder
	for i, b := range v.p.Blocks {
		formals := numbered("p", len(b.Params))
		bind := v.bind + bindTypes(formals, v.types(b.Params))
		name := fmt.Sprintf("block%d", i+1)
		if !quoted {
			out.WriteString(define(name, bind, v.out, v.node(b.Body)))
			// Let grind follow shared predicates without naming generated blocks.
			if v.encoding == directResult && v.out == "Bool" {
				fmt.Fprintf(&out, "attribute [grind =] %s\n", name)
			}
			// A short-circuit expression may join solely to return its phi.
			// Keep scalar proofs using simp [implementation] independent of
			// block numbering. Never unfold branches or checks by default.
			if n := b.Body; v.encoding == scalarResult && n.Kind == "return" && len(n.Checks) == 0 && len(n.Values) == 1 && n.Values[0].Op == "param" {
				fmt.Fprintf(&out, "attribute [simp] %s\n", name)
			}
			continue
		}
		code := fmt.Sprintf("code%d", i+1)
		out.WriteString(define(code, bind, "Vergo.Code "+par(v.out), v.quoteNode(b.Body)))
		args := append([]string{}, v.names...)
		args = append(args, formals...)
		out.WriteString("set_option linter.unusedSimpArgs false in\n")
		fmt.Fprintf(&out, "theorem block%d_valid%s : %s = Vergo.eval (%s) := by %s\n", i+1, bind, app(name, args), app(code, args), blockProof(b.Body, name, code))
	}
	return out.String()
}

// Unfold the current pair only. Rewriting with the independently proved
// edge lemmas prevents kernel reduction from expanding all branch paths.
func blockProof(n *Node, definitions ...string) string {
	lemmas := append(definitions, "Vergo.eval")
	seen := map[int]bool{}
	reflexive, parts := false, map[*Expr]bool{}
	var visit func(*Node)
	visit = func(n *Node) {
		reflexive = reflexive || slices.ContainsFunc(append(append([]*Expr{n.Cond}, n.Checks...), n.Values...), func(e *Expr) bool { return comparesWithItself(e, parts) })
		if n.Kind == "branch" {
			visit(n.Yes)
			visit(n.No)
		}
		if n.Kind == "jump" && !seen[n.Target] {
			seen[n.Target] = true
			lemmas = append(lemmas, fmt.Sprintf("← block%d_valid", n.Target))
		}
	}
	visit(n)
	if reflexive {
		lemmas = append(lemmas, "-eq_self")
	}
	return "simp only [" + strings.Join(lemmas, ", ") + "] <;> rfl"
}

// comparesWithItself reports whether e has a part such as a == a, perhaps with
// conversions. The model can leave conversions out, and then simp makes True of the
// part on one side of a lemma, which rfl does not see.
func comparesWithItself(e *Expr, seen map[*Expr]bool) bool {
	if e == nil || seen[e] {
		return false
	}
	seen[e] = true
	switch e.Op {
	case "==", "!=", "<", "<=", ">", ">=":
		steps := 1000
		if sameUnconverted(e.Args[0], e.Args[1], &steps) {
			return true
		}
	}
	return slices.ContainsFunc(e.Args, func(a *Expr) bool { return comparesWithItself(a, seen) })
}

// sameUnconverted compares two expressions without their conversions, for at most
// so many steps.
func sameUnconverted(a, b *Expr, steps *int) bool {
	for a.Op == "convert" {
		a = a.Args[0]
	}
	for b.Op == "convert" {
		b = b.Args[0]
	}
	if *steps--; *steps < 0 {
		return false
	}
	return a == b || a.Op == b.Op && a.ID == b.ID && a.Value == b.Value && a.Site == b.Site &&
		slices.EqualFunc(a.Args, b.Args, func(x, y *Expr) bool { return sameUnconverted(x, y, steps) })
}
