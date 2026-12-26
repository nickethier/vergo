package main

import (
	_ "embed"
	"strings"

	"github.com/nickethier/vergo/internal/check"
)

//go:embed rule_recursion.lean
var ruleRecursion string

// recursionModule knows how to follow functions that call themselves and loops
// over linked lists.
func recursionModule(loops func() (check.Compiled, error)) func() (check.Compiled, error) {
	return func() (check.Compiled, error) {
		base, err := loops()
		if err != nil {
			return check.Compiled{}, err
		}
		return check.CompileCached(check.Module{Name: "RuleRecursion", Source: ruleRecursion}, base)
	}
}

// callsItself reports whether a model has a function that calls itself or a
// type with pointers to itself.
func callsItself(model string) bool {
	return strings.Contains(model, "def runRec : Nat") && strings.Contains(model, "ranSelf") || hasLinkedType(model)
}

// hasLinkedType reports whether a model has a type with pointers to itself.
func hasLinkedType(model string) bool { return strings.Contains(model, "«nodes»") }

// withLinkedTypes adds an attempt that knows linked types to the proof of a rule
// without fuel.
func withLinkedTypes(model, proof string, library func() (check.Compiled, error)) (string, func() (check.Compiled, error)) {
	if !hasLinkedType(model) {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleArithmetic\n", "import RuleArithmetic\nimport RuleRecursion\n", 1)
	proof = strings.Replace(proof, "  first\n", "  first\n  | attempt recursion_rule\n", 1)
	recursion := recursionModule(loopModuleNamed(loopNeeds{}))
	return proof, func() (check.Compiled, error) {
		all, err := recursion()
		if err != nil {
			return all, err
		}
		others, err := library()
		return all.With(others), err
	}
}

// withRecursion adds the search for such functions to the proof of a rule.
func withRecursion(model, proof string, library func() (check.Compiled, error)) (string, func() (check.Compiled, error)) {
	if !callsItself(model) {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleRecursion\n", 1)
	proof = strings.Replace(proof, "\ntheorem proved ", "\nlearn_functions\n\ntheorem proved ", 1)
	proof = strings.Replace(proof, "    | loop_rule\n", "    | recursion_rule\n    | loop_rule\n", 1)
	return proof, recursionModule(library)
}
