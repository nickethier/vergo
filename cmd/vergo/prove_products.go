package main

import (
	_ "embed"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_product.lean
var ruleProduct string

// productModule proves what rules say about products that may not fit.
var productModule = newLibrary("RuleProduct", &ruleProduct, arithmeticModule)

// overflowTest finds a product that code divides by a variable to see whether
// it was too large, as in c := a * b; if c/b != a.
var overflowTest = regexp.MustCompile(`\* [a-zA-Z_][\w.]*\) % \d+\) / [a-zA-Z_]`)

// withProducts adds an attempt to the proof of a rule without loops that
// multiplies two variables, and what it needs to the libraries of the proof.
func withProducts(p *core.Program, model, contract, proof string, library libraries) (string, libraries) {
	var links strings.Builder
	for _, ns := range functionNamespaces(p, "", []string{"math/bits"}, "Mul64") {
		links.WriteString("link_mul64 " + ns + "\n")
		// The code of the function would only be in the way.
		proof = regexp.MustCompile(`([\[ ])`+regexp.QuoteMeta(ns)+`\.implementation\b`).ReplaceAllString(proof, "${1}"+ns+".written")
	}
	if links.Len() == 0 && !overflowTest.MatchString(model) {
		return proof, library
	}
	attempt := `  | attempt (
      (try simp only [Bool.false_eq_true, ↓reduceIte])
      (try simp (discharger := omega) only [RuleProduct.mul64_mod])
      (try simp (discharger := omega) only [RuleProduct.mul64])
      (repeat' split_if) <;> (try simp only [` + caseResult(model, contract) + `, reduceCtorEq, decide_eq_true_eq]) <;> products)
`
	proof = strings.Replace(proof, "import RuleArithmetic\n", "import RuleArithmetic\nimport RuleProduct\n", 1)
	proof = strings.Replace(proof, "  | done\n", "  | done\n"+attempt, 1)
	return beforeTheorem(proof, links.String()), append(library[:len(library):len(library)], productModule)
}
