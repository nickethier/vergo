package main

import (
	_ "embed"
	"regexp"
	"strings"
	"sync"
)

//go:embed rule_twins.lean
var ruleTwins string

var twinsModules sync.Map // from *proofLibrary to *proofLibrary

// twinsModule writes a shorter model of a rule that gives a text and a changed
// copy of it to the same function.
func twinsModule(loop *proofLibrary) *proofLibrary {
	m, _ := twinsModules.LoadOrStore(loop, newLibrary("RuleTwins", &ruleTwins, insideModule(loop)))
	return m.(*proofLibrary)
}

// changesBytes finds a loop over a text that replaces bytes of its copy and
// returns the copy.
var changesBytes = regexp.MustCompile(`(?m)^  \| next [^\n]*\(s\d+ : List \(BitVec 8\)\)[^\n]*\n  \| done \(r : List \(BitVec 8\)\)\n(?:[^\n]*\n){1,6}?def step \(\w+ : List \(BitVec 8\)\) [^\n]*\n[^\n]*\.set \(BitVec\.ofInt`)

// growsNumbers finds a loop that builds a list of numbers from what another
// function returns, in the same pass or in the one before.
var growsNumbers = regexp.MustCompile(`\.next \(s\d+ \+\+ \(\[(?:bound\d+(?:\.\d)?\] : List \(Int\)\)\)|s\d+\] : List \(Int\)\)\) bound\d)`)

// comparesCopies reports whether a model changes a copy of a text, and some
// function cuts a text at places that it has calculated before.
func comparesCopies(model string) bool {
	return growsNumbers.MatchString(model) && changesBytes.MatchString(model)
}

// twinAttempt uses the theorem that the command twin_rule proves. If there is
// none, it fails at once.
const twinAttempt = `    | within 2000000 => (
        have all : Contract := twin_rule_proof (by unfold TwinGoal; intros; inside_rule grow)
        unfold Contract at all
        apply all <;> assumption)
`

// withTwins adds an attempt with a shorter model before all others, which would
// only find out after a long time that they do not work for such a rule.
func withTwins(loop *proofLibrary, proof string) (string, *proofLibrary) {
	module := twinsModule(loop)
	proof = strings.Replace(proof, "import RuleInside\n", "import RuleInside\nimport "+module.name+"\n", 1)
	proof = strings.Replace(proof, "\ntheorem proved ", "\ntwin_rule\n\ntheorem proved ", 1)
	return strings.Replace(proof, "\n  first\n", "\n  first\n"+twinAttempt, 1), module
}
