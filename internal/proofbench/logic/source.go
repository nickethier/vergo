package logic

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/proofbench"
)

var leanTypes = map[string]string{"bool": "Bool", "u8": "BitVec 8", "u64": "BitVec 64"}
var ops = map[string]string{"add": "BitVec.add", "sub": "BitVec.sub", "lt": "BitVec.ult", "le": "BitVec.ule", "eq": "BEq.beq", "ite": "cond", "not": "Bool.not"}

// Source renders a closed Lean proposition and validates sorts, literal
// ranges, arities and all references before using them in source.
func Source(g proofbench.Goal) (string, error) {
	if g.Root < 0 || g.Root >= len(g.Nodes) || g.Nodes[g.Root].Sort != "bool" {
		return "", fmt.Errorf("invalid boolean root")
	}
	var out strings.Builder
	if len(g.Inputs) > 0 {
		out.WriteString("∀")
		for i, s := range g.Inputs {
			if leanTypes[s] == "" {
				return "", fmt.Errorf("invalid input sort %q", s)
			}
			fmt.Fprintf(&out, " (x%d : %s)", i, leanTypes[s])
		}
		out.WriteString(", ")
	}
	parts := make([]string, len(g.Nodes))
	// The text transport expands sharing. Bound all intermediate strings.
	budget := 1 << 20
	for i, n := range g.Nodes {
		v, err := render(n, g.Inputs, g.Nodes[:i], parts[:i])
		if err != nil {
			return "", fmt.Errorf("node %d: %w", i, err)
		}
		budget -= len(v)
		if budget < 0 {
			return "", fmt.Errorf("expanded goal too large")
		}
		parts[i] = v
	}
	fmt.Fprintf(&out, "Eq %s Bool.true", parts[g.Root])
	return out.String(), nil
}

func render(n proofbench.Node, inputs []string, nodes []proofbench.Node, parts []string) (string, error) {
	invalid := func() error { return fmt.Errorf("invalid %s node of sort %s", n.Op, n.Sort) }
	if leanTypes[n.Sort] == "" || n.Args == nil || len(n.Args) > 3 {
		return "", invalid()
	}
	var s [3]string
	var args []string
	for j, i := range n.Args {
		if i < 0 || i >= len(nodes) {
			return "", invalid()
		}
		s[j] = nodes[i].Sort
		args = append(args, parts[i])
	}
	if len(args) == 0 {
		switch n.Op {
		case "arg":
			i, e := strconv.Atoi(n.Value)
			if e == nil && i >= 0 && i < len(inputs) && strconv.Itoa(i) == n.Value && inputs[i] == n.Sort {
				return "x" + n.Value, nil
			}
		case "const":
			if n.Sort == "bool" {
				if n.Value == "true" || n.Value == "false" {
					return "Bool." + n.Value, nil
				}
			} else {
				width := map[string]int{"u8": 8, "u64": 64}[n.Sort]
				u, e := strconv.ParseUint(n.Value, 10, width)
				if e == nil && strconv.FormatUint(u, 10) == n.Value {
					return fmt.Sprintf("(BitVec.ofNat %d %d)", width, u), nil
				}
			}
		}
		return "", invalid()
	}
	if n.Value != "" {
		return "", invalid()
	}
	ok := false
	switch n.Op {
	case "ite":
		ok = len(args) == 3 && s[0] == "bool" && s[1] == n.Sort && s[2] == n.Sort
	case "not":
		ok = len(args) == 1 && s[0] == "bool" && n.Sort == "bool"
	case "eq":
		ok = len(args) == 2 && s[0] == s[1] && n.Sort == "bool"
	case "lt", "le":
		ok = len(args) == 2 && s[0] == s[1] && s[0] != "bool" && n.Sort == "bool"
	case "add", "sub":
		ok = len(args) == 2 && s[0] == s[1] && s[0] != "bool" && n.Sort == s[0]
	}
	if !ok {
		return "", invalid()
	}
	return "(" + ops[n.Op] + " " + strings.Join(args, " ") + ")", nil
}
