package main

import (
	_ "embed"
	"regexp"
	"slices"
	"strings"
	"sync"
)

//go:embed rule_steps.lean
var ruleSteps string

// stepsModule runs the code of a rule call by call.
var stepsModule = newLibrary("RuleSteps", &ruleSteps, arithmeticModule)

//go:embed rule_ends.lean
var ruleEnds string

//go:embed rule_readers.lean
var ruleReaders string

// readersModule sums up what each function does to a reader that it gets.
var readersModule = newLibrary("RuleReaders", &ruleReaders, stepsModule)

var endsModules sync.Map // from *proofLibrary to *proofLibrary

// endsModule goes on after a loop with any result of it. The library loop proves
// that the loop ends.
func endsModule(loop *proofLibrary) *proofLibrary {
	m, _ := endsModules.LoadOrStore(loop, newLibrary("RuleEnds", &ruleEnds, stepsModule, loop))
	return m.(*proofLibrary)
}

// unfolding finds the step of a proof that unfolds all functions of a model.
var unfolding = regexp.MustCompile(`(?m)^  try simp only \[(.*)\]$`)

// withSteps adds an attempt to a proof, before all others. It takes a second or
// two if it fails, and then the rest of the proof has as many steps as without it.
// With loops it first follows a few passes, which proves rules about loops that a
// constant limits. In code that reads messages or moves a cursor, it first sums up
// what each function does to a reader. At last it goes past each loop with any
// result of it, if the code reads messages.
func withSteps(model, contract, proof string, library libraries, loops bool) (string, libraries) {
	if strings.Contains(contract, "def ruleHolds") {
		return proof, library
	}
	// A function of package strings or path has its own library instead.
	readers := readsMessages(model) || handsOnCursor(model) && !strings.Contains(proof, "\nlink_")
	var values []string
	result := caseResult(model, contract)
	last := "  | contradiction | omega | ((repeat' split_if) <;> first | omega | settle)))\n"
	if loops {
		values, result = modelDefinitions(model), "Step.done.injEq"
		steps := "    | run_steps [" + strings.Join(values, ", ") + "]\n"
		steps = schemeSteps(proof, values) + steps
		if readers {
			steps = "    | run_readers [" + strings.Join(values, ", ") + "]\n" + steps
		}
		if readsMessages(model) {
			steps += "    | run_past_loops [" + strings.Join(values, ", ") + "]\n"
		}
		if strings.Contains(proof, twinAttempt) {
			proof = strings.Replace(proof, twinAttempt, twinAttempt+steps, 1)
		} else {
			proof = strings.Replace(proof, "\n  first\n", "\n  first\n"+steps, 1)
		}
	} else {
		names := unfolding.FindStringSubmatch(proof)
		if names == nil {
			return proof, library
		}
		for _, name := range strings.Split(names[1], ", ") {
			// The library has steps of its own for these.
			if !strings.HasPrefix(name, "bind_") {
				values = append(values, name)
			}
		}
		if strings.Contains(model, "def indexByte ") {
			values = append([]string{"index_absent", "index_here", "index_head", "index_later"}, values...)
		}
		if readers {
			proof = strings.Replace(proof, names[0], "  try run_readers ["+strings.Join(values, ", ")+"]\n"+names[0], 1)
		}
		steps := "run_steps ["
		if packsBytes(model) {
			steps = "run_steps long ["
			if strings.Contains(proof, "import RuleBits\n") {
				// A number that the rule writes as bytes and reads back.
				last = "  | opposites | omega | ((repeat' split_if) <;> first | omega | exact same_place (by omega) | bits | settle) | contradiction))\n"
			}
		}
		proof = strings.Replace(proof, names[0], "  try "+steps+strings.Join(values, ", ")+"]\n"+names[0], 1)
	}
	last = `macro_rules | ` + "`(tactic| last_step) => `" + `(tactic| (
  (try simp only [` + result + `, reduceCtorEq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]) <;> first
` + last
	if strings.Contains(model, "def indexByte ") && !loops {
		last = absentByte + last
	}
	module, name := stepsModule, "RuleSteps"
	if loops && readsMessages(model) {
		module, name = endsModule(library[0]), "RuleEnds"
	}
	proof = strings.Replace(proof, "import Contract\n", "import Contract\nimport "+name+"\n", 1)
	library = append(library[:len(library):len(library)], module)
	if readers {
		proof = strings.Replace(proof, "import Contract\n", "import Contract\nimport RuleReaders\n", 1)
		library = append(library, readersModule)
	}
	return beforeTheorem(proof, last), library
}

// readsMessages reports whether a model reads binary messages, through a reader or
// with a byte order. Rules about these are often true for any results of the loops
// in between. Elsewhere this is rare, and trying it takes a few seconds.
func readsMessages(model string) bool {
	return strings.Contains(model, "GoRecords.«Reader") || strings.Contains(model, "Endian»")
}

var (
	recordDefinition = regexp.MustCompile(`(?s)structure GoRecords\.«([^»]+)» where\n(.*?)  deriving`)
	recordField      = regexp.MustCompile(`(?m)^  («[^»]+») : (List |Int$)`)
	modelCondition   = regexp.MustCompile(`\(if (.*?) then `)
)

// handsOnCursor reports whether functions of a model get and return a struct with a
// list and a position in it, which their code compares with the length of the list.
func handsOnCursor(model string) bool {
	for _, record := range recordDefinition.FindAllStringSubmatch(model, -1) {
		var lists, numbers []string
		for _, f := range recordField.FindAllStringSubmatch(record[2], -1) {
			if f[2] == "Int" {
				numbers = append(numbers, "."+f[1])
			} else {
				lists = append(lists, "."+f[1]+".length")
			}
		}
		name := regexp.QuoteMeta("GoRecords.«" + record[1] + "»")
		if len(lists) == 0 || len(numbers) == 0 || !regexp.MustCompile(`(?m)^def implementation \(.*`+name+`.*\) : .*`+name+`|^  \| done .*`+name).MatchString(model) {
			continue
		}
		contains := func(names []string, condition string) bool {
			return slices.ContainsFunc(names, func(n string) bool { return strings.Contains(condition, n) })
		}
		for _, c := range modelCondition.FindAllStringSubmatch(model, -1) {
			if contains(lists, c[1]) && contains(numbers, c[1]) {
				return true
			}
		}
	}
	return false
}

// passesReaders reports whether a model hands a reader through many calls. A proof
// that first unfolds all of them has the whole message in each condition.
func passesReaders(model string) bool {
	return strings.Contains(model, "GoRecords.«Reader") && strings.Count(model, "\ndef implementation ") > 6
}

// absentByte lets the steps find out that a text has no such byte.
const absentByte = `theorem index_absent (xs : List (BitVec 8)) (c : BitVec 8) (h : c ∉ xs) : Vergo.indexByte xs c = -1 := by
  have : xs.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx; simp only [beq_eq_false_iff_ne]; intro same; exact h (same ▸ hx)
  simp only [Vergo.indexByte, this]
theorem index_here (xs ys : List (BitVec 8)) (c : BitVec 8) (h : c ∉ xs) : Vergo.indexByte (xs ++ c :: ys) c = xs.length := by
  have : xs.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx; simp only [beq_eq_false_iff_ne]; intro same; exact h (same ▸ hx)
  simp [Vergo.indexByte, List.findIdx?_append, this, List.findIdx?_cons]
theorem index_head (ys : List (BitVec 8)) (c : BitVec 8) : Vergo.indexByte (c :: ys) c = 0 := by
  simp [Vergo.indexByte, List.findIdx?_cons]
theorem index_later (x c : BitVec 8) (ys : List (BitVec 8)) (h : (x = c) = False) :
    Vergo.indexByte (x :: ys) c = RuleSteps.later (Vergo.indexByte ys c) := by
  have h : (x == c) = false := by simp only [beq_eq_false_iff_ne]; exact of_eq_false h
  simp only [Vergo.indexByte, List.findIdx?_cons, h, Bool.false_eq_true, ↓reduceIte, RuleSteps.later]
  cases ys.findIdx? (· == c) with
  | none => rfl
  | some i => simp only [Option.map_some]; split <;> omega
`

// packsBytes reports whether a model writes the bytes of numbers into a list or
// reads them, with a byte order or with shifts of its own.
func packsBytes(model string) bool {
	return readsMessages(model) || usesBits(model) && strings.Contains(model, ".set (")
}

// provedTheorem finds the theorem of a proof, with the names that it opens.
var provedTheorem = regexp.MustCompile(`(?m)^(open \w+ in\n)*theorem proved `)

// beforeTheorem adds commands right before the theorem of a proof.
func beforeTheorem(proof, commands string) string {
	at := provedTheorem.FindStringIndex(proof)
	if at == nil {
		return proof
	}
	return proof[:at[0]] + commands + "\n" + proof[at[0]:]
}

// chainsCalls reports whether a rule changes maps in several calls, one after
// another. Unfolding all of them at once can take longer than the whole proof.
func chainsCalls(model string) bool {
	return changesMaps(model) && strings.Count(model[strings.LastIndex(model, "def implementation"):], "(Vergo.Outcome.bind ") > 1
}
