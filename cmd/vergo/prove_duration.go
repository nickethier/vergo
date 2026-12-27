package main

import (
	_ "embed"
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_duration.lean
var ruleDuration string

//go:embed rule_duration_links.lean
var ruleDurationLinks string

// durationModule knows how time.ParseDuration rounds a fraction.
var durationModule = newLibrary("RuleDuration", &ruleDuration, floatWidths[1].module, runeModule, splitModule)

// durationParsers lists where the model of p has time.ParseDuration.
func durationParsers(p *core.Program) []string {
	return functionNamespaces(p, "", []string{"time"}, "ParseDuration")
}

func parsesDurations(p *core.Program) bool { return len(durationParsers(p)) != 0 }

// tryConstants makes a proof calculate the result of a rule first, which works if
// the rule parses only constants.
func tryConstants(proof string) string {
	return strings.Replace(proof, "\n  first\n", "\n  first\n    | constant_rule\n", 1)
}

// withDurations adds to a proof that time.ParseDuration ends without a panic, and
// that its duration is 0 if it fails. Unlike the functions in textLibraries it has
// no simpler definition, so which duration a text stands for is only known for
// constants.
func withDurations(p *core.Program, proof string) string {
	parsers := durationParsers(p)
	if len(parsers) == 0 {
		return proof
	}
	w := floatWidths[1]
	same, links, _ := strings.Cut(ruleFloatLinks, "-- What follows is repeated for each width.\n")
	facts := same + w.fill(links)
	for i, ns := range parsers {
		own := fmt.Sprintf("RuleDuration%d", i)
		facts += "namespace " + own + "\n" + strings.ReplaceAll(ruleDurationLinks, "NS", ns) + "end " + own + "\n"
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleDuration\n", 1)
	proof = strings.Replace(proof, "\n\n", "\nset_option linter.unusedVariables false\n\n"+facts+"\n", 1)
	return tryConstants(proof)
}
