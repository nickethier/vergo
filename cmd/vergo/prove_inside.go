package main

import (
	_ "embed"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_inside.lean
var ruleInside string

var insideModules sync.Map // from *proofLibrary to *proofLibrary

// insideModule proves rules from what is true before every pass of their loops.
func insideModule(loop *proofLibrary) *proofLibrary {
	m, _ := insideModules.LoadOrStore(loop, newLibrary("RuleInside", &ruleInside, loop))
	return m.(*proofLibrary)
}

// insidePass finds the code of one pass of a loop.
var insidePass = regexp.MustCompile(`(?m)^def step .*:=\n(.*)$`)

// callsLoop finds a call of a function with a loop, which gets the fuel of its caller.
var callsLoop = regexp.MustCompile(`implementation [^()]* (budget|fuel)\)`)

// cutsInside reports whether a pass of some loop in a model cuts a list, which
// panics if the numbers there do not fit.
func cutsInside(model string) bool {
	return slices.ContainsFunc(insidePass.FindAllStringSubmatch(model, -1), func(pass []string) bool {
		return strings.Contains(pass[1], ".panic") && strings.Contains(pass[1], ".take (")
	})
}

// worksInside reports whether a pass of some loop in a model cuts a list or
// runs another loop. Whether this panics or ends depends on what is true before
// every pass.
func worksInside(model string) bool {
	return cutsInside(model) || slices.ContainsFunc(insidePass.FindAllStringSubmatch(model, -1), func(pass []string) bool {
		return callsLoop.MatchString(pass[1])
	})
}

// withInside adds an attempt to a proof about loops, before loop_rule. That one
// looks for facts about whole lists, and needs more time to give up on such a loop.
// If a pass cuts a list and another attempt for shorter slices can follow, it
// leaves time for that. Rules with a standard library function that loop_rule
// knows go to that one at once.
func withInside(p *core.Program, model, proof string, library libraries, another bool) (string, libraries) {
	if !worksInside(model) || len(library) != 1 || splitsStrings(p) || runsStrings(p, "TrimSpace") || runsStrings(p, "EqualFold") {
		return proof, library
	}
	module := insideModule(library[0])
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport "+module.name+"\n", 1)
	attempts := "    | within 800000 => inside_rule\n    | loop_rule\n"
	if another && cutsInside(model) {
		attempts = "    | within 150000 => inside_rule\n    | within 50000 => loop_rule\n"
	}
	if comparesCopies(model) {
		proof, module = withTwins(library[0], proof)
	}
	proof = strings.Replace(proof, "\n    | loop_rule\n", "\n"+attempts, 1)
	return proof, append(library[:len(library):len(library)], module)
}
