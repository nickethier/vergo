package check

import (
	_ "embed"
	"strings"
)

//go:embed RuleCheck.lean
var ruleCheck string

// RuleVerdict says whether a proved rule constrains the Go code at all. It is
// advice about the rule and never affects whether a proof is accepted.
type RuleVerdict string

const (
	// RuleIgnoresCode means the rule never refers to the function.
	RuleIgnoresCode RuleVerdict = "ignores_code"
	// RuleAlwaysTrue means Lean proved the rule for an arbitrary function of
	// the same type, so no implementation could break it.
	RuleAlwaysTrue RuleVerdict = "always_true"
	// RuleDependsOnCode means the quick search did not find a proof that
	// works for every function. It is not evidence that the rule is useful.
	RuleDependsOnCode RuleVerdict = "depends_on_code"
	// RuleUnknown means the rule could not be inspected.
	RuleUnknown RuleVerdict = "unknown"
)

// RunAndInspectRule is RunModules followed, on success, by a look at the
// module named Contract.
func RunAndInspectRule(ms []Module) (version, output string, rule RuleVerdict, err error) {
	return runModules(ms, ruleCheck, nil)
}

// RunAndInspectGoRule is RunAndInspectRule for a rule that is itself the
// modeled Go function. The code it checks is then what the function calls. It
// tries the fallback, if there is one, when its module fails.
func RunAndInspectGoRule(ms []Module, fallback *Fallback) (version, output string, rule RuleVerdict, err error) {
	return runModules(ms, strings.Replace(ruleCheck, "def ruleInGo : Bool := false", "def ruleInGo : Bool := true", 1), fallback)
}

func ruleVerdict(out string) RuleVerdict {
	_, name, _ := strings.Cut(out, "vergo-rule: ")
	switch v := RuleVerdict(strings.TrimSpace(name)); v {
	case RuleIgnoresCode, RuleAlwaysTrue, RuleDependsOnCode:
		return v
	}
	return RuleUnknown
}
