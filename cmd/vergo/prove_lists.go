package main

import (
	_ "embed"
	"regexp"
	"strings"
)

//go:embed rule_lists.lean
var ruleLists string

// listsModule follows a rule past the loops over lists that it calls, and knows
// for each such loop what holds at every place of the list.
var listsModule = newLibrary("RuleLists", &ruleLists, arithmeticModule)

var (
	// loopPass finds what a loop does in one pass: its inputs and its code.
	loopPass = regexp.MustCompile(`(?m)^def step (.*)\n(.*)`)
	// middlePlace finds half of a number, as in a binary search.
	middlePlace = regexp.MustCompile(`>>> \(1 : Nat\)|\(Int\.tdiv [^\n]* 2\)`)
	// keptElement finds the next pass after an element was added to the result.
	keptElement = regexp.MustCompile(`\(\.next [^\n]*\+\+ \(?\[`)
)

// comparesLists reports whether withLists could help: the rule calls a binary
// search, or a loop that keeps elements of a list and another loop. It knows
// nothing about texts.
func comparesLists(model string) bool {
	loops, searches, keeps := 0, false, false
	for _, m := range loopPass.FindAllStringSubmatch(model, -1) {
		inputs, code := m[1], m[2]
		if strings.Contains(inputs, "List (BitVec 8)") {
			return false
		}
		if !strings.Contains(inputs, " : List (") {
			continue
		}
		loops++
		searches = searches || middlePlace.MatchString(code)
		keeps = keeps || keptElement.MatchString(code)
	}
	return searches || keeps && loops > 1
}

// withLists adds an attempt that uses what holds at every place of a list after
// a loop. It fails fast on loops of another kind.
func withLists(model, proof string, library libraries) (string, libraries) {
	if !comparesLists(model) || !strings.Contains(proof, "    | loop_rule\n") {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleLists\n", 1)
	// An attempt that can fail must not leave work for later.
	proof = strings.Replace(proof, "\ntheorem proved ", "\nset_option Elab.async false\n\ntheorem proved ", 1)
	proof = strings.Replace(proof, "\n  first\n", "\n  first\n    | within 1500000 => list_rule\n", 1)
	return proof, append(library[:len(library):len(library)], listsModule)
}
