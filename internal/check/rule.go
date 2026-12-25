package check

import (
	"context"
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
	return runModules(context.Background(), ms, ruleCheck, GoRuleOptions{})
}

// RunAndInspectGoRule is RunAndInspectRule for a rule that is itself the
// modeled Go function. The code it checks is then what the function calls. It
// stops when ctx ends.
func RunAndInspectGoRule(ctx context.Context, ms []Module, opts GoRuleOptions) (version, output string, rule RuleVerdict, err error) {
	return runModules(ctx, ms, strings.Replace(ruleCheck, "def ruleInGo : Bool := false", "def ruleInGo : Bool := true", 1), opts)
}

func ruleVerdict(out string) RuleVerdict {
	_, name, _ := strings.Cut(out, "vergo-rule: ")
	switch v := RuleVerdict(strings.TrimSpace(name)); v {
	case RuleIgnoresCode, RuleAlwaysTrue, RuleDependsOnCode:
		return v
	}
	return RuleUnknown
}
