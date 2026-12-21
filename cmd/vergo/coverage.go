package main

import (
	"fmt"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// This describes a goal, not a successful audit. Only check can promote its scope.
type coverageGoal struct {
	ModelSHA256 string   `json:"model_sha256"`
	Application string   `json:"application"`
	Function    string   `json:"function"`
	Inputs      []string `json:"represented_inputs"`
	Choices     []string `json:"universal_choices"`
	Budget      string   `json:"fuel,omitempty"`
	Proposition string   `json:"proposition"`
	Trust       string   `json:"trust_boundary"`
}

// Use the rendered calling convention, including its argument order, rather
// than guessing from the Go signature. Author predicates cannot choose a
// particular synthetic witness or weaken the requirement to return.
func returnCoverage(abi core.RenderInterface, model string) (coverageGoal, error) {
	g := coverageGoal{
		ModelSHA256: digest([]byte(model)),
		Application: "_root_.VergoReturnCoverage _root_.Contract.Domain _root_.Contract.Post",
		Function:    abi.Function,
		Inputs:      []string{},
		Choices:     []string{},
		Trust:       "Model only. Assumes Go loading, lowering and the reported representation and model assumptions. Post receives the entire returned value including modeled post-state."}
	if abi.MemoryWidth() != 0 || abi.WritableReceiver || abi.ReadOnlyReceiver {
		return g, fmt.Errorf("coverage: unsupported receiver or shared memory domain")
	}
	var inputs, args, types string
	var bounds []string
	witnesses, ok := abi.OrderWitnesses()
	if !ok {
		return g, fmt.Errorf("coverage: inconsistent map order witnesses for %s", abi.Function)
	}
	order, grow, fuel := false, false, false
	for i, b := range abi.Binders {
		switch {
		case abi.MapOrder && i >= witnesses:
			// Every value of a witness type selects an admissible order.
			name := "order"
			if abi.MapTraversals != 0 {
				name += strconv.Itoa(i - witnesses)
			}
			g.Choices = append(g.Choices, "("+name+" : "+b.Value.LeanType+")")
			args += " " + name
			order = true
		case b.Padding && i == 0 && abi.Adapter == "storage" && b.Name == "grow" && b.Value.LeanType == "Storage.Grow":
			g.Choices = append(g.Choices, "(grow : Storage.Grow)")
			args += " grow"
			grow = true
		case b.Padding && i == len(abi.Binders)-1 && abi.Adapter == "fuel-step" && b.Name == "fuel" && b.Value.LeanType == "Nat":
			g.Budget = "budget" + inputs
			args += " (" + g.Budget + ")"
			fuel = true
		case b.Padding:
			return g, fmt.Errorf("coverage: unsupported synthetic binder %s", b.Name)
		default:
			x := fmt.Sprintf("arg%d", len(g.Inputs))
			domain, err := represented(x, b.Value)
			if err != nil {
				return g, err
			}
			if domain != "" {
				bounds = append(bounds, domain)
			}
			g.Inputs = append(g.Inputs, "("+x+" : "+b.Value.LeanType+")")
			types += "(" + b.Value.LeanType + ") → "
			inputs += " " + x
			args += " " + x
		}
	}
	if order != abi.MapOrder || grow != (abi.Adapter == "storage") || fuel != (abi.Adapter == "fuel-step") {
		return g, fmt.Errorf("coverage: inconsistent synthetic binders for %s", abi.Function)
	}
	call := "_root_.implementation" + args
	post := "post" + inputs
	outcome := abi.LeanResult
	var returns string
	switch abi.Adapter {
	case "direct":
		if abi.MayPanic || abi.MayReject || abi.MayExhaust {
			return g, fmt.Errorf("coverage: unobservable failure")
		}
		returns = post + " (" + call + ")"
	case "storage", "checked-option":
		var ok bool
		outcome, ok = strings.CutPrefix(outcome, "Option ")
		if !ok {
			return g, fmt.Errorf("coverage: expected Option result")
		}
		returns = "∃ result, " + call + " = some result ∧ " + post + " result"
	case "fuel-step":
		if len(abi.Results) == 0 {
			return g, fmt.Errorf("coverage: missing step result")
		}
		var names, values []string
		for i, r := range abi.Results {
			names = append(names, fmt.Sprintf("r%d", i))
			values = append(values, r.LeanType)
		}
		outcome = strings.Join(values, " × ")
		results := strings.Join(names, " ")
		returns = "∃ " + results + ", " + call + " = .done " + results + " ∧ " + post + " (" + strings.Join(names, ", ") + ")"
	default:
		return g, fmt.Errorf("coverage: unsupported result adapter %s", abi.Adapter)
	}
	if len(g.Choices) > 0 {
		returns = "∀ " + strings.Join(g.Choices, " ") + ", " + returns
	}
	pre := strings.Join(append(bounds, "domain"+inputs), " ∧ ")
	exists, all := "", ""
	if len(g.Inputs) > 0 {
		bind := strings.Join(g.Inputs, " ") + ", "
		exists, all = "∃ "+bind, "∀ "+bind
	}
	// Elaborate in a separate module before importing any authored Lean.
	// Contract and Audit apply the same definition to qualified parameters.
	signature := "(domain : " + types + "Prop) (post : " + types + "(" + outcome + ") → Prop)"
	if fuel {
		signature += " (budget : " + types + "Nat)"
		g.Application += " _root_.Contract.Budget"
	}
	g.Proposition = "def VergoReturnCoverage " + signature + " : Prop :=\n  (" + exists + pre + ") ∧ (" + all + "(" + pre + ") → " + returns + ")"
	return g, nil
}

// Require the nonemptiness witness and the universal premise to satisfy
// the same representation bounds. In particular an out-of-range Nat alone
// cannot witness an inhabited uint8 domain.
func represented(x string, v core.RenderValue) (string, error) {
	switch {
	case v.LeanType == "Bool" || strings.HasPrefix(v.LeanType, "BitVec "):
		return "", nil
	case (v.LeanType == "Nat" || v.LeanType == "Int") && v.Min != "" && v.Max != "":
		return "(" + v.Min + " ≤ " + x + " ∧ " + x + " ≤ " + v.Max + ")", nil
	case v.Element != nil && v.Min != "" && v.Max != "":
		data := x
		size := x + ".length"
		if v.LeanType == "Window" {
			data = "(" + x + ".data ++ " + x + ".spare)"
			size = "Storage.cap " + x
		} else if strings.HasPrefix(v.LeanType, "Vector ") {
			data = x + ".toList"
			size = data + ".length"
		} else if !strings.HasPrefix(v.LeanType, "List ") {
			break
		}
		elem, err := represented("item", *v.Element)
		if err != nil {
			return "", err
		}
		pred := v.Min + " ≤ " + size + " ∧ " + size + " ≤ " + v.Max
		if elem != "" {
			pred += " ∧ (∀ item ∈ " + data + ", " + elem + ")"
		}
		if v.LeanType == "Window" {
			pred += " ∧ " + x + ".origin = 0 ∧ " + x + ".offset = 0"
		}
		return "(" + pred + ")", nil
	}
	return "", fmt.Errorf("coverage: no representation predicate for %s (%s)", v.GoType, v.LeanType)
}
