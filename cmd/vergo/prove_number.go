package main

import (
	_ "embed"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// What strconv.Itoa returns is proved in rule_number.lean for the loops of each
// Go release. The other files are the part of the proof that names the functions
// in the model of a rule.
//
//go:embed rule_number.lean
var ruleNumber string

//go:embed rule_number_go126.lean
var ruleNumberGo126 string

//go:embed rule_number_go127.lean
var ruleNumberGo127 string

// numberWriters are the functions that strconv.FormatInt calls for base 10.
var numberWriters = []struct {
	callees []string
	proof   *string
}{
	{[]string{"small", "formatBase10"}, &ruleNumberGo126},
	{[]string{"small", "numDigits", "formatBase10"}, &ruleNumberGo127},
}

// numberModule has the definition of the digits in the model of fmt.Sprintf
// under another name, because a model can have both.
var numberModule = sync.OnceValues(func() (check.Compiled, error) {
	digits := strings.NewReplacer("namespace Vergo", "namespace RuleNumber", "end Vergo", "end RuleNumber").Replace(core.DecimalSource())
	return check.CompileCached(check.Module{Name: "RuleNumber", Source: digits + "\n" + ruleNumber})
})

// sameDecimal shows that the digits in the model of fmt.Sprintf are the same.
const sameDecimal = `theorem same_digits (k n : Nat) (rest) : Vergo.digits k n rest = RuleNumber.digits k n rest := by
  induction k generalizing n rest with
  | zero => rfl
  | succ k ih => rw [Vergo.digits, RuleNumber.digits, ih]
theorem same_decimal (n : Int) : Vergo.decimal n = RuleNumber.decimal n := by
  rw [Vergo.decimal, RuleNumber.decimal, same_digits]
`

// withNumbers adds what is known about each function that writes a number to a
// proof and its library.
func withNumbers(p *core.Program, model, proof string, library func() (check.Compiled, error)) (string, func() (check.Compiled, error)) {
	facts := numberFactsFor(p, "", model)
	if facts == "" {
		return proof, library
	}
	if writesNumbers(model) {
		facts = sameDecimal + facts
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleNumber\n", 1)
	proof = strings.Replace(proof, "\n\n", "\n\n"+facts+"\n", 1)
	return proof, func() (check.Compiled, error) {
		numbers, err := numberModule()
		if err != nil {
			return numbers, err
		}
		loops, err := library()
		return loops.With(numbers), err
	}
}

// numberFactsFor proves what each such function in p returns. The model of p is in
// the namespace ns.
func numberFactsFor(p *core.Program, ns, model string) string {
	if proof := numberProof(p); proof != "" && ns != "" {
		if writesNumbers(model) {
			proof = strings.Replace(proof, ".done (decimal i) := by\n  unfold", ".done (Vergo.decimal i) := by\n  rw [same_decimal]\n  unfold", 1)
		}
		return strings.ReplaceAll(proof, "FORMAT", "_root_"+ns)
	}
	var out strings.Builder
	for i, c := range p.Callees {
		out.WriteString(numberFactsFor(c, ns+"."+core.CalleeNamespace(i), model))
	}
	return out.String()
}

// numberProof is the proof for p, or empty if p does not write a number in a way
// that Vergo knows.
func numberProof(p *core.Program) string {
	if p.Bits != 64 || p.Function != "FormatInt" || !strings.HasSuffix(p.Package, "strconv") {
		return ""
	}
	var callees []string
	for _, c := range p.Callees {
		callees = append(callees, c.Function)
	}
	for _, w := range numberWriters {
		if slices.Equal(callees, w.callees) {
			return *w.proof
		}
	}
	return ""
}
