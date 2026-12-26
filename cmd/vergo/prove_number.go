package main

import (
	"fmt"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/contracts"
	"github.com/nickethier/vergo/internal/core"
)

// numberWriters are the functions that strconv.FormatInt calls for base 10 in
// each Go release, with the tactic from DecimalText.lean that proves the result.
var numberWriters = []struct {
	callees []string
	tactic  string
}{
	{[]string{"small", "formatBase10"}, "decimal_go126"},
	{[]string{"small", "numDigits", "formatBase10"}, "decimal_go127"},
}

// numberModule is about the code that strconv.Itoa runs.
var numberModule = sync.OnceValues(func() (check.Compiled, error) {
	source, _ := contracts.Support("DecimalText")
	return check.CompileCached(check.Module{Name: "DecimalText", Source: source})
})

// sameDecimal shows that the digits in the model of fmt.Sprintf are the same.
const sameDecimal = `theorem same_digits (k n : Nat) (rest) : Vergo.digits k n rest = DecimalText.digits k n rest := by
  induction k generalizing n rest with
  | zero => rfl
  | succ k ih => rw [Vergo.digits, DecimalText.digits, ih]
theorem same_decimal (n : Int) : Vergo.decimal n = DecimalText.decimal n := by
  rw [Vergo.decimal, DecimalText.decimal, same_digits]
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
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport DecimalText\n", 1)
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
	if tactic := numberTactic(p); tactic != "" && ns != "" {
		ns = "_root_" + ns
		decimal, same := "DecimalText.decimal", ""
		if writesNumbers(model) {
			decimal, same = "Vergo.decimal", "  simp only [same_decimal]\n"
		}
		return fmt.Sprintf(`theorem %[1]s.written : ∀ i : Int, -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 → ∀ f : Nat, 21 ≤ f → %[1]s.implementation i f = .done (%[2]s i) := by
%[3]s  %[4]s %[5]d %[1]s
`, ns, decimal, same, tactic, p.Bits)
	}
	var out strings.Builder
	for i, c := range p.Callees {
		out.WriteString(numberFactsFor(c, ns+"."+core.CalleeNamespace(i), model))
	}
	return out.String()
}

// numberTactic proves what p returns. It is empty if p does not write a number in
// a way that Vergo knows.
func numberTactic(p *core.Program) string {
	if p.Bits != 64 || p.Function != "FormatInt" || !strings.HasSuffix(p.Package, "strconv") {
		return ""
	}
	var callees []string
	for _, c := range p.Callees {
		callees = append(callees, c.Function)
	}
	for _, w := range numberWriters {
		if slices.Equal(callees, w.callees) {
			return w.tactic
		}
	}
	return ""
}
