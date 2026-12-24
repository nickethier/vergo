package main

import (
	_ "embed"
	"fmt"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
)

//go:embed rule_loop.lean
var ruleLoop string

var loopModule = sync.OnceValues(func() (check.Compiled, error) {
	arithmetic, err := arithmeticModule()
	if err != nil {
		return check.Compiled{}, err
	}
	return check.Compile(check.Module{Name: "RuleLoop", Source: ruleLoop}, arithmetic)
})

// loopProof proves a rule that needs the results of loops, its own or those of
// functions that it calls. The search in rule_loop.lean reads the model itself.
// The proof first follows up to the given number of passes of the rule's own
// loop one by one, unless it is 0.
func loopProof(model string, passes int) string {
	attempt := ""
	if passes != 0 {
		names := append(modelDefinitions(model), "entry")
		if usesFloats(model) {
			names = append(names, floatDefinitions...)
		}
		attempt = strings.NewReplacer(
			"PASSES", fmt.Sprint(passes),
			"UNFOLD", strings.Join(names, ", "),
		).Replace(unrollProof)
	}
	return `import Contract
import RuleLoop
set_option linter.unusedSimpArgs false

-- The search has a smaller limit of its own.
set_option maxHeartbeats 4000000

theorem proved : Contract := by
  unfold Contract
  intros
  first
` + attempt + `    | loop_rule
    | fail "` + noProof + `"
`
}

// unrollProof follows a loop that a constant ends early, such as one over a
// fixed package variable. It needs no facts about the loop.
const unrollProof = `    | within 1000000 => (
        simp only [UNFOLD]
        repeat' split_if
        all_goals first
          | (refine ⟨0, ?_⟩; settle; done)
          | (exfalso; omega)
          | (
            refine ⟨PASSES, ?_⟩
            iterate PASSES all_goals (try (
              rw [run]
              simp only [step]
              simp (config := { decide := true }) only [Int.reduceAdd, Int.reduceNeg, BitVec.toInt_ofInt, Int.reduceBmod,
                Nat.reducePow, ↓reduceIte]
              repeat' split_if
              all_goals try simp only []))
            all_goals try subst_vars
            all_goals first | rfl | (settle; done) | (simp_all; done) | (grind; done)))
`
