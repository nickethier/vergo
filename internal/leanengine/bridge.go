package leanengine

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// CheckBridge checks one conditional instantiation in the private worker.
// It proves neither premise. A caller must separately audit the concrete
// implementation and every requirement, and regenerate the complete plan.
func (a *Adapter) CheckBridge(ctx context.Context, b mc.Bridge) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	text, err := renderBridge(b)
	if err != nil {
		return err
	}
	if _, err := a.exchange(ctx, "summary", sha256.Sum256([]byte(text)), text); err != nil {
		return fmt.Errorf("summary bridge: %w", err)
	}
	return ctx.Err()
}

var errBridge = errors.New("invalid scalar summary bridge")

// The summary calculus admits only the original L1 scalar fragment.
func bridgeSort(t logic.Sort) string {
	switch t {
	case logic.Bool:
		return "Bool"
	case logic.BV8:
		return "BitVec 8"
	case logic.BV64:
		return "BitVec 64"
	}
	return ""
}

// bridgeGoal uses only immutable L1 nodes. Metadata such as program names
// and source labels never reaches Lean.
func bridgeGoal(o *logic.Obligation, width uint8) (logic.Spec, string, []string, error) {
	if o == nil {
		return logic.Spec{}, "", nil, errBridge
	}
	s := o.Spec()
	if len(s.Nodes) == 0 || len(s.Dependencies) != 0 || width != 0 && s.Width != width {
		return logic.Spec{}, "", nil, errBridge
	}
	for _, sort := range s.Inputs {
		if bridgeSort(sort) == "" {
			return logic.Spec{}, "", nil, errBridge
		}
	}
	for _, n := range s.Nodes {
		if bridgeSort(n.Sort) == "" {
			return logic.Spec{}, "", nil, errBridge
		}
		switch n.Op {
		case logic.Arg, logic.Const, logic.Add, logic.Sub, logic.Lt, logic.Le, logic.Eq, logic.Not, logic.Ite:
		default:
			return logic.Spec{}, "", nil, errBridge
		}
	}
	text, parts, err := renderTarget(s)
	return s, text, parts, err
}

var bridgeVar = regexp.MustCompile(`\bx[0-9]+\b`)

// exactInstance compares the expansion one token at a time. Replacing x1
// must not touch x10 or recursively replace variables inside actuals.
func exactInstance(pattern, actual string, values []string) bool {
	for {
		m := bridgeVar.FindStringIndex(pattern)
		if m == nil {
			return pattern == actual
		}
		i, err := strconv.Atoi(pattern[m[0]+1 : m[1]])
		if err != nil || i >= len(values) {
			return false
		}
		rest, ok := strings.CutPrefix(actual, pattern[:m[0]])
		if !ok {
			return false
		}
		actual, ok = strings.CutPrefix(rest, values[i])
		if !ok {
			return false
		}
		pattern = pattern[m[1]:]
	}
}

func renderBridge(b mc.Bridge) (string, error) {
	if b.Site.Callee != b.Callee.Target || b.Callee.Target.Package == "" || b.Callee.Target.Name == "" || b.Label == "" {
		return "", errBridge
	}
	if len(b.Arguments) >= 128 || len(b.Callee.Clauses) > 128 || len(b.Requirements) > 128 {
		return "", logic.ErrLimit
	}
	fact, _, parts, err := bridgeGoal(b.Fact, 0)
	if err != nil {
		return "", err
	}
	if len(fact.Inputs) == 0 {
		return "", errBridge
	}
	n := len(fact.Inputs) - 1
	caller := fact.Inputs[:n]
	slot := fmt.Sprintf("x%d", n)
	var guards []string
	var goal, proof, params, givens strings.Builder
	for i, t := range caller {
		fmt.Fprintf(&params, " (x%d : %s)", i, bridgeSort(t))
		fmt.Fprintf(&givens, " x%d", i)
	}
	for i, h := range fact.Assumptions {
		if strings.Contains(parts[h], slot) {
			return "", errBridge
		}
		guards = append(guards, parts[h])
		fmt.Fprintf(&params, " (h%d : Eq %s Bool.true)", i, parts[h])
		fmt.Fprintf(&givens, " h%d", i)
	}
	// Each argument is an expression graph, not an assumption that the
	// actual equals an arbitrary value. Recover only the left operand.
	var args []string
	var signature []logic.Sort
	var formal, actual strings.Builder
	goal.WriteString("∀ (f : ")
	for i, o := range b.Arguments {
		arg, _, nodes, err := bridgeGoal(o, fact.Width)
		if err != nil {
			return "", err
		}
		if len(arg.Inputs) != n+1 || !slices.Equal(arg.Inputs[:n], caller) || len(arg.Assumptions) != 0 {
			return "", errBridge
		}
		eq := arg.Nodes[arg.Conclusion]
		if eq.Op != logic.Eq || nodes[eq.Args[1]] != slot || strings.Contains(nodes[eq.Args[0]], slot) {
			return "", errBridge
		}
		term := nodes[eq.Args[0]]
		args = append(args, term)
		signature = append(signature, arg.Inputs[n])
		fmt.Fprintf(&goal, "%s → ", bridgeSort(arg.Inputs[n]))
		fmt.Fprintf(&formal, " x%d", i)
		actual.WriteString(" " + term)
		if actual.Len() > maxText {
			return "", logic.ErrLimit
		}
	}
	fmt.Fprintf(&goal, "%s) (himpl : ", bridgeSort(fact.Inputs[n]))
	if len(signature) > 0 {
		goal.WriteString("∀")
		for i, t := range signature {
			fmt.Fprintf(&goal, " (x%d : %s)", i, bridgeSort(t))
		}
		goal.WriteString(", ")
	}
	proof.WriteString("fun f himpl")
	var reqs strings.Builder
	var post string
	labels := map[string]bool{}
	count := 0
	for _, clause := range b.Callee.Clauses {
		if labels[clause.Label] || clause.Label == "" {
			return "", errBridge
		}
		labels[clause.Label] = true
		pred, _, p, err := bridgeGoal(clause.Predicate, fact.Width)
		if err != nil {
			return "", err
		}
		if len(pred.Assumptions) != 0 {
			return "", errBridge
		}
		term := p[pred.Conclusion]
		switch clause.Kind {
		case mc.Requires:
			if !slices.Equal(pred.Inputs, signature) || count >= len(b.Requirements) {
				return "", errBridge
			}
			req, text, r, err := bridgeGoal(b.Requirements[count], fact.Width)
			if err != nil {
				return "", err
			}
			if !slices.Equal(req.Inputs, caller) || len(req.Assumptions) != len(guards) || !exactInstance(term, r[req.Conclusion], args) {
				return "", errBridge
			}
			for i, h := range req.Assumptions {
				if r[h] != guards[i] {
					return "", errBridge
				}
			}
			fmt.Fprintf(&goal, "Eq %s Bool.true → ", term)
			fmt.Fprintf(&reqs, " (r%d : %s)", count, text)
			fmt.Fprintf(&proof, " r%d", count)
			count++
		case mc.Ensures:
			if !slices.Equal(pred.Inputs, append(signature, fact.Inputs[n])) {
				return "", errBridge
			}
			if clause.Label == b.Label {
				post = term
			}
		default:
			return "", errBridge
		}
		if goal.Len()+reqs.Len() > maxText {
			return "", logic.ErrLimit
		}
	}
	if count != len(b.Requirements) || post == "" || !exactInstance(post, parts[fact.Conclusion], append(args, slot)) {
		return "", errBridge
	}
	// Use a local let for the final slot on both sides. Lean checks the
	// specialization by definitional equality without a tactic or an axiom.
	fmt.Fprintf(&goal, "(let x%d := (f%s); Eq %s Bool.true))%s%s, (let %s := (f%s); Eq %s Bool.true)", len(args), formal.String(), post, reqs.String(), params.String(), slot, actual.String(), parts[fact.Conclusion])
	fmt.Fprintf(&proof, "%s => himpl%s", givens.String(), actual.String())
	for i := range count {
		fmt.Fprintf(&proof, " (r%d%s)", i, givens.String())
	}
	if goal.Len()+proof.Len()+1 > maxText {
		return "", logic.ErrLimit
	}
	return goal.String() + "\t" + proof.String(), nil
}
