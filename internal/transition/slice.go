package transition

import (
	_ "embed"
	"fmt"
)

//go:embed slice.lean
var sliceInterpreter string

// SliceCertificate compares the independently rendered step with an
// interpretation of the typed two-index IR, including all invalid states.
func SliceCertificate(p *Program) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	if p.Result != "int" || len(p.Slots) != 2 || p.Slots[0].Init.Kind != "const" || p.Slots[1].Init.Kind != "len" {
		return "", fmt.Errorf("expected two index slots initialized by a literal and length")
	}
	return fmt.Sprintf(sliceInterpreter, uint64(1)<<(p.Bits-1), sliceNode(p.Step), p.Slots[0].Init.Value), nil
}

func sliceExpr(e *Expr) string {
	switch e.Kind {
	case "arg":
		return ".key" // the sole scalar argument
	case "slot":
		return []string{".lo", ".hi"}[e.Index]
	case "const":
		return "(.lit " + e.Value + ")"
	case "len":
		return ".size"
	case "read":
		return "(.read " + sliceExpr(e.Y) + ")"
	}
	op := map[string]string{"+": "add", "-": "sub", "/": "div"}[e.Kind]
	return "(." + op + " " + sliceExpr(e.X) + " " + sliceExpr(e.Y) + ")"
}
func sliceNode(n *Node) string {
	switch n.Kind {
	case "return":
		return "(.done " + sliceExpr(n.Values[0]) + ")"
	case "next":
		return "(.next " + sliceExpr(n.Values[0]) + " " + sliceExpr(n.Values[1]) + ")"
	}
	c := n.Cond
	op := map[string]string{"==": "eq", "!=": "ne", "<": "lt", "<=": "le", ">": "gt", ">=": "ge"}[c.Kind]
	return fmt.Sprintf("(.branch .%s %s %s %s %s)", op, sliceExpr(c.X), sliceExpr(c.Y), sliceNode(n.Yes), sliceNode(n.No))
}
