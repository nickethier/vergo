package main

import (
	_ "embed"
	"fmt"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_loop.lean
var ruleLoop string

//go:embed rule_loop_proof.lean
var ruleLoopProof string

var loopModule = sync.OnceValues(func() (check.Compiled, error) {
	arithmetic, err := arithmeticModule()
	if err != nil {
		return check.Compiled{}, err
	}
	return check.Compile(check.Module{Name: "RuleLoop", Source: ruleLoop}, arithmetic)
})

// loopProof states what a proof about this loop has to show for one pass, for
// the tactics in rule_loop.lean to find. The proof first follows up to the given
// number of passes one by one, unless it is 0.
func loopProof(model string, f core.RenderInterface, passes int) string {
	var inputs, loopVars, types strings.Builder
	var xs, before, after, blanks []string
	for _, b := range f.Binders {
		if !b.Padding {
			xs = append(xs, fmt.Sprintf("x%d", len(xs)))
			fmt.Fprintf(&inputs, " (%s : %s)", xs[len(xs)-1], b.Value.LeanType)
		}
	}
	for i, v := range f.Slots {
		before, after, blanks = append(before, fmt.Sprintf("s%d", i)), append(after, fmt.Sprintf("a%d", i)), append(blanks, "_")
		fmt.Fprintf(&loopVars, " (%s : %s)", before[i], v.LeanType)
		fmt.Fprintf(&types, "%s → ", v.LeanType)
	}
	names := modelDefinitions(model)
	if usesFloats(model) {
		names = append(names, floatDefinitions...)
	}
	unroll := ""
	if passes != 0 {
		unroll = fmt.Sprintf("    | within 1000000 => (unroll %d)\n", passes)
	}
	return strings.NewReplacer(
		"UNROLL", unroll,
		"INPUTS", strings.TrimSpace(inputs.String()), "STATE", strings.TrimSpace(loopVars.String()), "TYPES → ", types.String(),
		"XS", strings.Join(xs, " "), "BEFORE", strings.Join(before, " "), "AFTER", strings.Join(after, " "), "BLANKS", strings.Join(blanks, " "),
		"SLOTS", fmt.Sprint(len(f.Slots)), "DEFINITIONS", strings.Join(names, " "),
		"UNFOLD", strings.Join(append(names, "entry"), ", "),
	).Replace(ruleLoopProof)
}
