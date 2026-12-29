package quint

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"reflect"
	"strings"
	"time"
)

// BMCObservationResult refers to one independent search. Step counts
// transitions from the initial state, which may itself be a witness.
type BMCObservationResult struct {
	Reached  bool
	Step     int
	ITF      []byte
	Duration time.Duration
}

func validBMCSelectors(module, name string) bool {
	return simpleSelector.MatchString(module) && simpleSelector.MatchString(name) && module != "_" && name != "_"
}

// CheckBMCObservation asks Apalache to find one named observation using
// Quint's own negation. Disable default invariants for this invocation so a
// safety violation cannot count as a witness. Check safety separately.
func (r *Runner) CheckBMCObservation(ctx context.Context, opts BMCOpts, name string) (*BMCObservationResult, error) {
	if !validBMCSelectors(opts.Main, name) || opts.MaxSteps <= 0 {
		return nil, errors.New("bounded observation requires a module, observation identifier and positive safety bound")
	}
	args := []string{"verify", "--backend=apalache", "--no-invariant", "--observation=" + name}
	args = append(args, runFlags(opts.Main, "", 0, opts.MaxSteps, "")...)
	op := fmt.Sprintf("Apalache observation %q", name)
	out, err := r.runJSON(ctx, opts.Spec, op, args, "observed", "not observed", true)
	if err != nil {
		return nil, err
	}
	trace, err := checkBMCStage(out, opts, name)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", op, err)
	}
	result := &BMCObservationResult{Duration: out.duration}
	if out.status == "not observed" {
		return result, nil
	}
	if out.captureErr != nil {
		return nil, fmt.Errorf("%s: read witness: %w", op, out.captureErr)
	}
	step, err := ValidateWitnessITF(out.itf, trace, opts.MaxSteps)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", op, err)
	}
	result.Reached, result.Step, result.ITF = true, step, out.itf
	return result, nil
}

// Only a positive observation may carry a trace. For witness-bearing
// targets inspect both runs' compiled selectors, not just the exit status.
// The Quint 0.35 verifying stage also contains compiler tables unrelated
// to the verdict. Keep those opaque.
func checkBMCStage(out jsonOutput, opts BMCOpts, goal string) (json.RawMessage, error) {
	if goal == "" && !opts.RequireSelectors {
		// Legacy standalone checks do not require IR selectors, but an
		// explicit counterexample contradicts even a successful exit.
		var result struct {
			Trace, Violated, Violation, Reached json.RawMessage
			Errors                              []json.RawMessage
		}
		if err := json.Unmarshal(out.raw, &result); err != nil {
			return nil, err
		}
		if result.Trace != nil || result.Violated != nil || result.Violation != nil || result.Reached != nil || len(result.Errors) != 0 {
			return nil, errors.New("contradictory safety result")
		}
		return nil, nil
	}
	doc, err := witnessJSON(out.raw)
	if err != nil {
		return nil, err
	}
	stage, _ := doc.(map[string]any)
	for k := range stage {
		switch k {
		case "stage", "warnings", "modules", "table", "types", "effects", "errors", "status", "invariants", "main":
			continue
		case "reached", "trace":
			if out.status == "observed" {
				continue
			}
		case "message":
			if out.status == "not observed" && stage[k] == "Observation not reached" {
				continue
			}
		}
		return nil, fmt.Errorf("unexpected %s in %q result", k, out.status)
	}
	issues, _ := stage["errors"].([]any)
	if stage["stage"] != "verifying" || stage["main"] != opts.Main || issues == nil || len(issues) != 0 {
		return nil, errors.New("missing or mismatched Quint verification stage")
	}
	invariants, _ := stage["invariants"].([]any)
	if goal == "" {
		if len(invariants) != 1 || invariants[0] != opts.Invariant {
			return nil, errors.New("wrong Quint safety invariant")
		}
	} else if invariants == nil || len(invariants) != 0 {
		return nil, errors.New("expected isolated observation search")
	}
	if err := checkBMCSelectors(stage, opts, goal); err != nil {
		return nil, err
	}
	if out.status != "observed" {
		return nil, nil
	}
	reached, _ := stage["reached"].([]any)
	if len(reached) != 1 || reached[0] != goal || stage["trace"] == nil {
		return nil, fmt.Errorf("expected witness for exactly %q", goal)
	}
	return json.Marshal(stage["trace"])
}

func checkBMCSelectors(stage map[string]any, opts BMCOpts, goal string) error {
	modules, _ := stage["modules"].([]any)
	var declarations []any
	for _, item := range modules {
		m, _ := item.(map[string]any)
		if m["name"] == opts.Main {
			if declarations != nil {
				return errors.New("duplicate Quint main module")
			}
			declarations, _ = m["declarations"].([]any)
			if declarations == nil {
				return errors.New("missing Quint declarations")
			}
		}
	}
	wrapper, op, property := "q::inv", "and", opts.Invariant
	if goal != "" {
		wrapper, op, property = "q::noObservation0", "not", goal
	}
	defs := map[string]map[string]any{}
	for _, item := range declarations {
		d, _ := item.(map[string]any)
		name, _ := d["name"].(string)
		if name != "init" && name != "step" && name != property && !strings.HasPrefix(name, "q::") {
			continue
		}
		if defs[name] != nil || d["kind"] != "def" {
			return fmt.Errorf("ambiguous or invalid Quint definition %q", name)
		}
		defs[name] = d
	}
	// Two actions and one predicate, with one compiler wrapper each.
	if len(defs) != 6 {
		return errors.New("missing or unexpected Quint selector or definition")
	}
	table, _ := stage["table"].(map[string]any)
	for _, name := range []string{"init", "step"} {
		action := defs["q::"+name]
		ref, _ := action["expr"].(map[string]any)
		if action["qualifier"] != "action" || defs[name]["qualifier"] != "action" || !resolvesTo(table, ref, defs[name]) {
			return fmt.Errorf("invalid Quint action selector %q", name)
		}
	}
	if goal != "" {
		expr, _ := defs[goal]["expr"].(map[string]any)
		if defs[goal]["qualifier"] != "observation" {
			return fmt.Errorf("expected a named observation %q", goal)
		}
		switch expr["kind"] {
		case "bool", "name", "app", "let":
		default:
			return fmt.Errorf("invalid Quint observation expression for %q", goal)
		}
	}
	d := defs[wrapper]
	expr, _ := d["expr"].(map[string]any)
	args, _ := expr["args"].([]any)
	if d["qualifier"] != "val" || expr["kind"] != "app" || expr["opcode"] != op || len(args) != 1 {
		return fmt.Errorf("invalid Quint wrapper %q", wrapper)
	}
	ref, _ := args[0].(map[string]any)
	if !resolvesTo(table, ref, defs[property]) {
		return fmt.Errorf("expected %s(%s) in Quint wrapper %q", op, property, wrapper)
	}
	return nil
}

// Quint resolves a reference through its expression ID. Displayed names
// alone do not establish which declaration the solver received.
func resolvesTo(table, ref, def map[string]any) bool {
	refID, _ := ref["id"].(json.Number)
	defID, _ := def["id"].(json.Number)
	r, errRef := refID.Int64()
	d, errDef := defID.Int64()
	if errRef != nil || errDef != nil || r <= 0 || d <= 0 || ref["kind"] != "name" || ref["name"] != def["name"] {
		return false
	}
	row, _ := table[refID.String()].(map[string]any)
	return row["id"] == defID && row["kind"] == "def" && row["name"] == def["name"] &&
		reflect.DeepEqual(row["qualifier"], def["qualifier"]) && reflect.DeepEqual(row["expr"], def["expr"])
}
