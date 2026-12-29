package main

import (
	_ "embed"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed time_facts.lean
var timeFactsSource string

//go:embed date_facts.lean
var dateFactsSource string

//go:embed rule_calendar.lean
var ruleCalendar string

//go:embed rule_time.lean
var ruleTimes string

//go:embed rule_date.lean
var ruleDates string

// calendarModule holds the facts about dates that no model changes.
var calendarModule = generatedLibrary("RuleCalendar", func() string {
	return core.CalendarDefinitions("RuleCalendar") + ruleCalendar
})

// timeModule holds the steps that use the facts about a model.
var timeModule = generatedLibrary("RuleTime", func() string {
	return "import RuleArithmetic\n\n" + ruleTimes + ruleDates
}, arithmeticModule)

var timeStructure = regexp.MustCompile(`(?m)^def mono \(t : (\S+)\) : Prop`)

// usesTimes reports whether the modeled functions use times, so that the model
// has short definitions for the calls of package time.
func usesTimes(model string) bool { return strings.Contains(model, "\nnamespace Vergo.Time\n") }

// usesDates reports whether the model also has the definitions for the calendar.
func usesDates(model string) bool { return strings.Contains(model, "\ndef dayNumber ") }

// dateHint says what is most likely missing in a rule about dates.
const dateHint = " Vergo knows nothing about how far a time zone is from UTC. If the rule depends on that, call UTC() before Year, Day, Hour and the like."

// timeNames unfolds what does not depend on the moment: the location of a time, and
// that the offset of UTC is zero.
func timeNames(model string) []string {
	names := []string{"Vergo.Time.utc", "Vergo.Time.loc", "RuleTimes.moved_loc", "RuleTimes.add_loc", "RuleTimes.fromUnix_loc", "RuleTimes.fromMilli_loc"}
	if !usesDates(model) {
		return names
	}
	for _, name := range dateNames {
		names = append(names, "Vergo.Time."+name)
	}
	return append(names, "RuleTimes.utcDate_loc", "RuleTimes.zoneDate_loc", "RuleTimes.offset_nil", "RuleTimes.offset_utc", "Int.add_zero", "true_or", "or_true", "↓reduceIte", "BitVec.reduceEq")
}

var dateNames = []string{
	"date", "year", "month", "day", "yearDay", "weekday", "clock", "hour", "minute", "secondOf", "inZone", "makeDate", "addDate",
	"offset", "yearDayOf",
}

// timeFacts says what a proof needs to know about these definitions. It names the
// structure that the model has for a time.
func timeFacts(model string) string {
	m := timeStructure.FindStringSubmatch(model)
	if m == nil {
		return ""
	}
	text := timeFactsSource
	if usesDates(model) {
		text += dateFactsSource
	}
	return strings.ReplaceAll(text, "TIME", m[1])
}

// moreSteps raises the limits of rule_proof.lean for rules about dates. Their
// proofs have many small lemmas, and Lean counts the steps of checking each one.
var moreSteps = strings.NewReplacer(
	"maxHeartbeats := 300000 * 1000", "maxHeartbeats := 900000 * 1000",
	"set_option maxHeartbeats 1000000\n", "set_option maxHeartbeats 4000000\n",
)

// withTimes makes a proof with timeFacts import the steps that use them.
func withTimes(model, proof string, library libraries) (string, libraries) {
	if !usesTimes(model) || !strings.Contains(proof, "\nnamespace RuleTimes\n") {
		return proof, library
	}
	library = append(library[:len(library):len(library)], timeModule)
	if usesDates(model) {
		proof = moreSteps.Replace(proof)
		return "import RuleTime\nimport RuleCalendar\n" + proof, append(library, calendarModule)
	}
	return "import RuleTime\n" + proof, library
}

// timeCalls is an attempt that turns a rule about times into one about whole
// numbers, call by call. An argument can depend on a condition, so it splits the
// rule into its cases along the way.
func timeCalls(model, cases string) string {
	step := "time_step | split_if"
	if usesDates(model) {
		step = "guard_step | date_step | time_step | far_day | date_split | far_date | same_days"
	}
	return `  | attempt (
      (repeat' first | ` + step + `) <;>
      (try simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_false, decide_eq_false_iff_not, Bool.and_eq_true] at *) <;>
      first
      | (
` + cases + `)
      | (simp_all <;> grind; done))
`
}
