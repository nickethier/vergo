package main

import (
	_ "embed"
	"regexp"
	"strings"
)

//go:embed rule_steps.lean
var ruleSteps string

// stepsModule runs the code of a rule without loops call by call.
var stepsModule = newLibrary("RuleSteps", &ruleSteps, arithmeticModule)

// unfolding finds the step of a proof that unfolds all functions of a model.
var unfolding = regexp.MustCompile(`(?m)^  try simp only \[(.*)\]$`)

// withSteps adds an attempt to the proof of a rule without loops, before the
// one that unfolds every function. It takes a second or two if it fails, and
// then the rest of the proof has as many steps as without it.
func withSteps(model, contract, proof string, library libraries) (string, libraries) {
	if strings.Contains(contract, "def ruleHolds") {
		return proof, library
	}
	names := unfolding.FindStringSubmatch(proof)
	if names == nil {
		return proof, library
	}
	var values []string
	for _, name := range strings.Split(names[1], ", ") {
		// The library has steps of its own for these.
		if !strings.HasPrefix(name, "bind_") {
			values = append(values, name)
		}
	}
	last := `macro_rules | ` + "`(tactic| last_step) => `" + `(tactic| (
  (try simp only [` + caseResult(model, contract) + `, reduceCtorEq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]) <;> first
  | contradiction | omega | ((repeat' split_if) <;> first | omega | settle)))
`
	proof = strings.Replace(proof, "import Contract\n", "import Contract\nimport RuleSteps\n", 1)
	proof = strings.Replace(proof, "\ntheorem proved ", "\n"+last+"\ntheorem proved ", 1)
	proof = strings.Replace(proof, names[0], "  try run_steps ["+strings.Join(values, ", ")+"]\n"+names[0], 1)
	return proof, append(library[:len(library):len(library)], stepsModule)
}

// chainsCalls reports whether a rule changes maps in several calls, one after
// another. Unfolding all of them at once can take longer than the whole proof.
func chainsCalls(model string) bool {
	return changesMaps(model) && strings.Count(model[strings.LastIndex(model, "def implementation"):], "(Vergo.Outcome.bind ") > 1
}
