package main

import (
	_ "embed"
	"regexp"
	"strings"
)

//go:embed time_facts.lean
var timeFactsSource string

//go:embed rule_time.lean
var ruleTimes string

var timeStructure = regexp.MustCompile(`(?m)^def mono \(t : (\S+)\) : Prop`)

// usesTimes reports whether the modeled functions use times, so that the model
// has short definitions for the calls of package time.
func usesTimes(model string) bool { return strings.Contains(model, "\nnamespace Vergo.Time\n") }

// timeFacts says what a proof needs to know about these definitions. It names the
// structure that the model has for a time.
func timeFacts(model string) string {
	m := timeStructure.FindStringSubmatch(model)
	if m == nil {
		return ""
	}
	return strings.ReplaceAll(timeFactsSource+ruleTimes, "TIME", m[1])
}

// timeCalls is an attempt that turns a rule about times into one about whole
// numbers, call by call. An argument can depend on a condition, so it splits the
// rule into its cases along the way.
func timeCalls(cases string) string {
	return `  | attempt (
      (repeat' first | time_step | split_if) <;>
      (try simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, decide_eq_false_iff_not, Bool.and_eq_true] at *) <;>
      first
      | (
` + cases + `)
      | (simp_all <;> grind; done))
`
}
