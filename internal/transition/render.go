package transition

import (
	"fmt"
	"strings"
)

// Render emits the byte-loop profile. Each next field reads the old state.
// The fixed 256 visits suffice for Sum8 including its final exit test. Other
// loops may exhaust that budget; none never represents a successful return.
func Render(p *Program) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	if p.Result != "uint8" {
		return "", fmt.Errorf("byte renderer requires uint8 result")
	}
	// Names are generated from positional IDs, never copied from Go source.
	inputs := make([]string, len(p.Inputs))
	slots := make([]string, len(p.Slots))
	updates := make([]string, len(p.Slots))
	initial := make([]string, len(p.Slots))
	for i := range inputs {
		inputs[i] = fmt.Sprintf("x%d", i)
	}
	for i, slot := range p.Slots {
		init, err := byteTerm(slot.Init)
		if err != nil {
			return "", err
		}
		slots[i] = fmt.Sprintf("s%d", i)
		updates[i] = fmt.Sprintf("v%d", i)
		initial[i] = init
	}
	body, err := byteNode(p.Step, "  ")
	if err != nil {
		return "", err
	}
	binders := func(names []string) string {
		if len(names) == 0 {
			return ""
		}
		return " (" + strings.Join(names, " ") + " : Nat)"
	}
	params, fields := binders(inputs), binders(slots)
	args := ""
	if len(inputs) > 0 {
		args = " " + strings.Join(inputs, " ")
	}
	next := strings.Join(updates, " ")
	var model strings.Builder
	model.WriteString("import Std\n\ninductive Step where\n")
	fmt.Fprintf(&model, "  | next%s\n", fields)
	model.WriteString("  | done (r : Nat)\n  deriving DecidableEq, Repr\n\n")
	model.WriteString("set_option linter.unusedVariables false in\n")
	fmt.Fprintf(&model, "def step%s%s : Step :=\n  %s\n\n", params, fields, body)
	fmt.Fprintf(&model, "def run%s : Nat → %sOption Nat\n", params, strings.Repeat("Nat → ", len(slots)))
	fmt.Fprintf(&model, "  | 0%s => none\n", strings.Repeat(", _", len(slots)))
	fmt.Fprintf(&model, "  | fuel+1, %s =>\n", strings.Join(slots, ", "))
	fmt.Fprintf(&model, "    match step%s %s with\n", args, strings.Join(slots, " "))
	fmt.Fprintf(&model, "    | .next %s => run%s fuel %s\n", next, args, next)
	model.WriteString("    | .done r => some r\n\n")
	fmt.Fprintf(&model, "def implementation%s : Option Nat :=\n  run%s 256 %s\n", params, args, strings.Join(initial, " "))
	return model.String(), nil
}

func byteNode(n *Node, indent string) (string, error) {
	if n.Kind == "branch" {
		c, err := byteTerm(n.Cond)
		if err != nil {
			return "", err
		}
		sub := indent + "  "
		yes, err := byteNode(n.Yes, sub)
		if err != nil {
			return "", err
		}
		no, err := byteNode(n.No, sub)
		if err != nil {
			return "", err
		}
		return "if " + c + " then\n" + sub + yes + "\n" + indent + "else\n" + sub + no, nil
	}
	tag := ".next"
	if n.Kind == "return" {
		tag = ".done"
	}
	parts := []string{tag}
	for _, v := range n.Values {
		s, err := byteTerm(v)
		if err != nil {
			return "", err
		}
		parts = append(parts, s)
	}
	return strings.Join(parts, " "), nil
}

func byteTerm(e *Expr) (string, error) {
	switch e.Kind {
	case "arg":
		return fmt.Sprintf("x%d", e.Index), nil
	case "slot":
		return fmt.Sprintf("s%d", e.Index), nil
	case "const":
		return e.Value, nil
	case "+", "-", "<", "<=", ">", ">=", "==", "!=":
	default:
		return "", fmt.Errorf("unsupported byte operator %q", e.Kind)
	}
	x, err := byteTerm(e.X)
	if err != nil {
		return "", err
	}
	y, err := byteTerm(e.Y)
	if err != nil {
		return "", err
	}
	switch e.Kind {
	case "+":
		return "((" + x + " + " + y + ") % 256)", nil
	case "-":
		return "((" + x + " + 256 - " + y + ") % 256)", nil
	}
	op := map[string]string{"<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "=", "!=": "≠"}[e.Kind]
	return "(" + x + " " + op + " " + y + ")", nil
}
