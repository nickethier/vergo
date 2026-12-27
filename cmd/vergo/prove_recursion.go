package main

import (
	_ "embed"
	"slices"
	"strings"
	"sync"
)

//go:embed rule_recursion.lean
var ruleRecursion string

var recursionModules sync.Map // from the *proofLibrary for loops to another one

// recursionModule knows how to follow functions that call themselves and loops
// over linked lists.
func recursionModule(loops *proofLibrary) *proofLibrary {
	m, _ := recursionModules.LoadOrStore(loops, newLibrary("RuleRecursion", &ruleRecursion, loops))
	return m.(*proofLibrary)
}

// callsItself reports whether a model has a function that calls itself or a
// type with pointers to itself.
func callsItself(model string) bool {
	return strings.Contains(model, "def runRec : Nat") && strings.Contains(model, "ranSelf") || hasLinkedType(model)
}

// hasLinkedType reports whether a model has a type with pointers to itself.
func hasLinkedType(model string) bool { return strings.Contains(model, "«nodes»") }

// withLinkedTypes adds an attempt that knows linked types to the proof of a rule
// without fuel, and what it needs to the libraries of the proof.
func withLinkedTypes(model, proof string, library libraries) (string, libraries) {
	if !hasLinkedType(model) {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleArithmetic\n", "import RuleArithmetic\nimport RuleRecursion\n", 1)
	proof = strings.Replace(proof, "  first\n", "  first\n  | attempt recursion_rule\n", 1)
	loops := loopNeeds{sort: slices.Contains(library.all(), sortModule)}
	return proof, append(slices.Clip(library), recursionModule(loops.module()))
}

// withRecursion adds the search for such functions to the proof of a rule. The
// first library is the one for loops.
func withRecursion(model, proof string, library libraries) (string, libraries) {
	if !callsItself(model) {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleRecursion\n", 1)
	proof = strings.Replace(proof, "\ntheorem proved ", "\nlearn_functions\n\ntheorem proved ", 1)
	proof = strings.Replace(proof, "    | loop_rule\n", "    | recursion_rule\n    | loop_rule\n", 1)
	return proof, append(slices.Clip(library), recursionModule(library[0]))
}
