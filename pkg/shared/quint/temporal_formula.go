package quint

import (
	"encoding/json"
	"errors"
	"fmt"
	"strings"
)

// goint reads the model with its own frontend. Check that Quint's frontend
// takes the same selectors, and that the property is a temporal definition of
// this name, before attributing a diagnostic to it.
func (opts TemporalOpts) compiledFormula(data string) (string, error) {
	var ir struct {
		Stage, Main string
		Errors      []json.RawMessage
		Modules     []struct {
			Name         string
			Declarations []struct {
				Kind, Name, Qualifier string
				Expr                  json.RawMessage
			}
		}
	}
	if err := json.Unmarshal([]byte(data), &ir); err != nil {
		return "", fmt.Errorf("read Quint temporal compilation: %w", err)
	}
	if ir.Stage != "compiling" || ir.Main != opts.Main || len(ir.Errors) != 0 || len(ir.Modules) != 1 || ir.Modules[0].Name != opts.Main {
		return "", errors.New("expected one successfully compiled Quint main module")
	}
	want := map[string]string{
		"q::init":          opts.Init,
		"q::step":          opts.Step,
		"q::temporalProps": opts.Temporal,
	}
	var formula string
	seen := map[string]bool{}
	for _, d := range ir.Modules[0].Declarations {
		expected, wrapper := want[d.Name]
		if !wrapper && d.Name != opts.Temporal {
			continue
		}
		var expr temporalExpr
		if d.Kind != "def" || json.Unmarshal(d.Expr, &expr) != nil || expr.Kind == "" {
			return "", fmt.Errorf("invalid Quint definition %q", d.Name)
		}
		if seen[d.Name] {
			return "", fmt.Errorf("ambiguous Quint definition %q", d.Name)
		}
		seen[d.Name] = true
		if wrapper {
			if d.Name == "q::temporalProps" {
				if d.Qualifier != "temporal" || expr.Kind != "app" || expr.Opcode != "and" || len(expr.Args) != 1 {
					return "", errors.New("expected exactly one compiled temporal selector")
				}
				expr = expr.Args[0]
			}
			if expr.Kind != "name" || expr.Name != expected {
				return "", fmt.Errorf("Quint %s does not select %s", d.Name, expected)
			}
			continue
		}
		if d.Qualifier != "temporal" {
			return "", fmt.Errorf("expected a temporal definition of %s", d.Name)
		}
		formula = expr.render()
		if formula == "" {
			// Keep lambdas, let bindings and unfamiliar forms intact.
			formula = string(d.Expr)
		}
	}
	if len(seen) != len(want)+1 || formula == "" {
		return "", fmt.Errorf("missing Quint selectors or temporal definition of %s", opts.Temporal)
	}
	return formula, nil
}

type temporalExpr struct {
	Kind, Name, Opcode string
	Value              json.RawMessage
	Args               []temporalExpr
}

// Render common Quint expressions in prefix notation. Preserve references to
// named helpers instead of pretending to infer the scheduling assumptions.
func (e temporalExpr) render() string {
	switch e.Kind {
	case "name":
		return e.Name
	case "app":
		args := make([]string, len(e.Args))
		for i, arg := range e.Args {
			args[i] = arg.render()
			if args[i] == "" {
				return ""
			}
		}
		return e.Opcode + "(" + strings.Join(args, ", ") + ")"
	case "int", "str", "bool":
		return string(e.Value)
	}
	return ""
}
