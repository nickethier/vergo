package conform

import (
	"fmt"
	"math/big"
	"slices"

	"github.com/nickethier/vergo/internal/core"
)

type comparison struct {
	Guard
	source      string
	left, right int
	constant    *big.Int
}

func (g comparison) test(row []string) bool {
	right := g.constant
	if g.right >= 0 {
		right = rank(row[g.right])
	}
	cmp := rank(row[g.left]).Cmp(right)
	switch g.Op {
	case "==":
		return cmp == 0
	case "!=":
		return cmp != 0
	case "<":
		return cmp < 0
	case ">":
		return cmp > 0
	case "<=":
		return cmp <= 0
	case ">=":
		return cmp >= 0
	}
	panic("unvalidated guard")
}

func compileGuards(p *core.Program, axes []axis, declared []Guard) ([]comparison, error) {
	var out []comparison
	find := func(path string) int {
		return slices.IndexFunc(axes, func(a axis) bool { return a.field.Path == path })
	}
	compile := func(g Guard, source string) error {
		c := comparison{Guard: g, source: source, left: find(g.Left), right: find(g.Right)}
		if c.left < 0 {
			return fmt.Errorf("unknown guard input %q", g.Left)
		}
		f := axes[c.left].field
		switch g.Op {
		case "==", "!=":
		case "<", ">", "<=", ">=":
			if f.Type == "bool" {
				return fmt.Errorf("cannot order boolean guard")
			}
		default:
			return fmt.Errorf("invalid comparison %q", g.Op)
		}
		if c.right < 0 {
			if err := validateValues([]Field{f}, []string{g.Right}); err != nil {
				return err
			}
			c.constant = rank(g.Right)
		} else if f.Type != axes[c.right].field.Type {
			return fmt.Errorf("guard type mismatch: %s and %s", g.Left, g.Right)
		}
		out = append(out, c)
		return nil
	}
	for _, g := range declared {
		if err := compile(g, "declared"); err != nil {
			return nil, err
		}
	}
	if g, ok := entryGuard(p); ok {
		if err := compile(g, "ir.entry"); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// Only infer an unconditional, check-free entry comparison. Evaluating a
// nested branch out of context would overcount hits on unreachable paths.
func entryGuard(p *core.Program) (Guard, bool) {
	n := p.Entry
	if n.Kind != "branch" || len(n.Checks) != 0 || len(n.ReceiverStores) != 0 || len(p.ReceiverStores) != 0 || len(n.Cond.Args) != 2 {
		return Guard{}, false
	}
	reverse := map[string]string{"==": "==", "!=": "!=", "<": ">", "<=": ">=", ">": "<", ">=": "<="}
	op := n.Cond.Op
	if reverse[op] == "" {
		return Guard{}, false
	}
	a, b := n.Cond.Args[0], n.Cond.Args[1]
	if a.Op == "const" {
		a, b = b, a
		op = reverse[op]
	}
	path := func(x *core.Expr) string {
		if x.Op == "arg" {
			return fmt.Sprintf("input[%d]", x.ID)
		}
		if x.Op == "field" && x.Args[0].Op == "arg" {
			arg := x.Args[0]
			return fmt.Sprintf("input[%d].%s", arg.ID, p.Records[arg.Type].Fields[x.ID].Name)
		}
		return ""
	}
	g := Guard{Left: path(a), Op: op, Right: path(b)}
	if b.Op == "const" {
		g.Right = b.Value
	}
	return g, g.Left != "" && g.Right != "" && a.Type == b.Type
}
