package modpilot

import (
	"context"
	"fmt"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/logic"
)

// Only the advisory field may change, including when discovery or display
// fails. Never mix suggestions from a second load with unrelated sites.
func appendAdvice(ctx context.Context, req Request, r *Report) {
	unavailable := func(reason string) {
		if len(reason) > maxFormula {
			reason = "diagnostic too long"
		}
		r.Advice = []Advice{{Detail: "Suggestions unavailable. " + reason}}
	}
	ideas, err := condition.Suggest(ctx, req.Dir, req.Scope)
	if err != nil {
		unavailable(err.Error())
		return
	}
	if len(ideas) != len(r.Operations) {
		unavailable("Operation inventory changed.")
		return
	}
	var rows []Advice
	remaining := logic.MaxBytes
	for i, idea := range ideas {
		s, op := idea.Site, r.Operations[i]
		loc := fmt.Sprintf("%s:%d:%d", s.At.File, s.At.Line, s.At.Column)
		if op.Owner != s.Owner || op.Operation != s.Operation || op.Path != s.Path || op.Location != loc || !slices.Equal(op.Inputs, s.Inputs) || op.Claim != fmt.Sprintf("%x", s.Goal.ID()) {
			unavailable("Operation inventory changed.")
			return
		}
		formula, conditional, err := adviceFormula(s)
		if err != nil {
			unavailable(err.Error())
			return
		}
		detail := idea.Detail
		if conditional {
			detail = "Review existing guards and entry assumptions. They may already suffice. " + detail
		}
		remaining -= len(formula) + len(detail) + len(loc) + len(s.Path) + len(s.Owner.Name) + len(s.Owner.Package)
		for _, site := range idea.Affected {
			remaining -= len(site.Path) + len(site.At.Filename) + len(site.Caller.Name) + len(site.Caller.Package) + len(site.Callee.Name) + len(site.Callee.Package)
		}
		if remaining < 0 {
			unavailable(logic.ErrLimit.Error())
			return
		}
		rows = append(rows, Advice{Target: s.Owner, Location: loc, Path: s.Path, Condition: formula, Domain: idea.Domain, Detail: detail, Affected: idea.Affected})
	}
	r.Advice = rows
}

const maxFormula = 4096

// Show the implication on valid Go inputs. Omit only the representation
// constraints. Preserve all path conditions, including earlier checks.
// Bound intermediate terms too: a small DAG may have an enormous tree.
func adviceFormula(site condition.SafetySite) (string, bool, error) {
	s := site.Goal.Spec()
	if len(s.Inputs) != len(site.Inputs) || site.Admissible < 0 || site.Admissible > len(s.Assumptions) || len(s.Dependencies) != 0 || len(s.Nodes) == 0 {
		return "", false, fmt.Errorf("invalid safety context")
	}
	terms := make([]string, len(s.Nodes))
	budget := 16 * maxFormula
	for i, n := range s.Nodes {
		args := n.Args
		var text string
		switch n.Op {
		case logic.Arg:
			text = site.Inputs[n.Value]
		case logic.Const:
			if n.Sort == logic.Bool {
				text = strconv.FormatBool(n.Value == 1)
			} else {
				text = strconv.FormatUint(n.Value, 10)
			}
		case logic.Not:
			if child := s.Nodes[args[0]]; child.Op == logic.Eq {
				text = "(" + terms[child.Args[0]] + " != " + terms[child.Args[1]] + ")"
			} else {
				text = "!(" + terms[args[0]] + ")"
			}
		case logic.Ite:
			guard, yes, no := terms[args[0]], terms[args[1]], terms[args[2]]
			if n.Sort == logic.Bool && s.Nodes[args[2]].Op == logic.Const && s.Nodes[args[2]].Value == 0 {
				text = "(" + guard + " && " + yes + ")"
			} else {
				text = "if(" + guard + ", " + yes + ", " + no + ")"
			}
		case logic.Add, logic.Sub, logic.Lt, logic.Le, logic.Eq:
			op := map[logic.Op]string{logic.Add: "+", logic.Sub: "-", logic.Lt: "<", logic.Le: "<=", logic.Eq: "=="}[n.Op]
			text = "(" + terms[args[0]] + " " + op + " " + terms[args[1]] + ")"
			if n.Op == logic.Add || n.Op == logic.Sub {
				if n.Sort == logic.BV8 {
					text = "uint8" + text
				} else {
					text = "uint64" + text
				}
			}
		default:
			return "", false, fmt.Errorf("unsupported formula operation")
		}
		budget -= len(text)
		if budget < 0 || len(text) > maxFormula {
			return "", false, logic.ErrLimit
		}
		terms[i] = text
	}
	var result strings.Builder
	hyps := s.Assumptions[site.Admissible:]
	for i, id := range hyps {
		if i > 0 {
			result.WriteString(" && ")
		}
		result.WriteString(terms[id])
		if result.Len() > maxFormula {
			return "", false, logic.ErrLimit
		}
	}
	if len(hyps) > 0 {
		result.WriteString(" ⇒ ")
	}
	result.WriteString(terms[s.Conclusion])
	if result.Len() > maxFormula {
		return "", false, logic.ErrLimit
	}
	return result.String(), len(hyps) > 0, nil
}
