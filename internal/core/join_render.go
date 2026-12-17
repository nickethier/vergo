package core

import (
	"fmt"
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
	var visit func(*Node)
	visit = func(n *Node) {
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
	return "simp only [" + strings.Join(lemmas, ", ") + "] <;> rfl"
}
