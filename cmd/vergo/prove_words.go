package main

import (
	_ "embed"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_words.lean
var ruleWords string

// wordsModule proves what rules say about shifts and masks of a variable width,
// and what the functions of package math/bits return.
var wordsModule = newLibrary("RuleWords", &ruleWords, bitsModule)

// wordCounts are the functions of math/bits that wordsModule knows. For each it
// has a command such as link_len64, which finds the function in a model.
var wordCounts = []string{"Len64", "Len32", "TrailingZeros64", "TrailingZeros32", "OnesCount64", "OnesCount32"}

// variableShift finds shifts of 1, or of all bits, by a number that is not a
// constant, with which code makes masks.
var variableShift = regexp.MustCompile(` <<< \((min [^0-9]|[^)]*[a-zA-Z])`)

// withWords adds an attempt to the proof of a rule without loops, and what it
// needs to the libraries of the proof. It is the first attempt, because the
// others can take long to find out that a width is not a constant.
func withWords(p *core.Program, model, contract, proof string, library libraries) (string, libraries) {
	var links strings.Builder
	var names []string
	for _, name := range wordCounts {
		for _, ns := range functionNamespaces(p, "", []string{"math/bits"}, name) {
			names = append(names, "← "+ns+".counted", ns+".implementation")
			links.WriteString("link_" + strings.ToLower(name) + " " + ns + "\n")
			// The code of the function would only be in the way.
			proof = regexp.MustCompile(`([\[ ])`+regexp.QuoteMeta(ns)+`\.implementation\b`).ReplaceAllString(proof, "${1}"+ns+".counted")
		}
	}
	// Before the first function, a model defines what a shift of any type is.
	_, code, _ := strings.Cut(model, "def implementation")
	if links.Len() == 0 && !variableShift.MatchString(code) {
		return proof, library
	}
	result := caseResult(model, contract)
	attempt := `  | attempt (
      (try simp only [List.length_set, List.length_replicate, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, not_true_eq_false, ne_eq, Nat.reduceLT, ↓reduceIte] at *)
      (try open_structs)
      (try word_counts)
      (repeat' split_if) <;> (try simp only [` + result + `, decide_eq_true_eq] at *) <;> (try open_structs) <;> first | omega | ((try word_counts at *) <;> words))
`
	if links.Len() != 0 {
		attempt = `  | attempt (
      (try simp only [signed_word, Bool.false_eq_true, ↓reduceIte])
      (repeat' split_plain) <;> first
        | omega
        | (count_cases <;> (repeat' (split_if <;> (try count_values))) <;> first | omega | word_bound | word_close))
` + attempt + `  | attempt (
      -- The code itself settles some rules in which only its input is unknown.
      simp only [` + strings.Join(names, ", ") + `]
      (try simp only [` + result + `])
      bits)
`
	}
	proof = strings.Replace(proof, "import RuleBits\n", "import RuleBits\nimport RuleWords\n", 1)
	proof = strings.Replace(proof, "\ntheorem proved ", "\n"+links.String()+"\nopen RuleWords in\ntheorem proved ", 1)
	proof = strings.Replace(proof, "  | done\n", "  | done\n"+attempt, 1)
	return proof, append(library[:len(library):len(library)], wordsModule)
}
