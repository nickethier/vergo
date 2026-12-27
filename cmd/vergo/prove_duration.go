package main

import (
	_ "embed"
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_duration.lean
var ruleDuration string

//go:embed rule_duration_links.lean
var ruleDurationLinks string

// durationModule knows how time.ParseDuration rounds a fraction, and proves
// rules that parse constants.
var durationModule = libraryModule("RuleDuration", &ruleDuration, func() (check.Compiled, error) {
	floats, err := floatWidths[1].module()
	if err != nil {
		return check.Compiled{}, err
	}
	text, err := runeSplitModule()
	return floats.With(text), err
})

// durationParsers lists where the model of p has time.ParseDuration.
func durationParsers(p *core.Program) []string {
	return functionNamespaces(p, "", []string{"time"}, "ParseDuration")
}

func parsesDurations(p *core.Program) bool { return len(durationParsers(p)) != 0 }

// withDurations adds to a proof and its library that time.ParseDuration ends
// without a panic, and that its duration is 0 if it fails. Unlike the functions in
// textLibraries it has no simpler definition, so which duration a text stands
// for is only known for constants.
func withDurations(p *core.Program, proof string, library func() (check.Compiled, error)) (string, func() (check.Compiled, error)) {
	parsers := durationParsers(p)
	if len(parsers) == 0 {
		return proof, library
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
	proof = strings.Replace(proof, "\n  first\n", "\n  first\n    | constant_rule\n", 1)
	return proof, func() (check.Compiled, error) {
		durations, err := durationModule()
		if err != nil {
			return durations, err
		}
		loops, err := library()
		return loops.With(durations), err
	}
}
