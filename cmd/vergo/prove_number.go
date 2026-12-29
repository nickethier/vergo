package main

import (
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/contracts"
	"github.com/nickethier/vergo/internal/core"
)

// numberWriters are the functions that strconv.FormatInt and strconv.AppendUint call
// for base 10 in each Go release. The tactics in DecimalText.lean end with the release.
var numberWriters = []struct {
	callees []string
	release string
}{
	{[]string{"small", "formatBase10"}, "go126"},
	{[]string{"small", "numDigits", "formatBase10"}, "go127"},
}

// numberModule is about the code that strconv.Itoa runs.
var numberModule = generatedLibrary("DecimalText", func() string {
	source, _ := contracts.Support("DecimalText")
	return source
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
// proof.
func withNumbers(p *core.Program, model, proof string) string {
	facts := numberFactsFor(p, "", model)
	if facts == "" {
		return proof
	}
	if writesNumbers(model) {
		facts = sameDecimal + facts
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport DecimalText\n", 1)
	return strings.Replace(proof, "\n\n", "\n\n"+facts+"\n", 1)
}

// numberFactsFor proves what each such function in p returns. The model of p is in
// the namespace ns.
func numberFactsFor(p *core.Program, ns, model string) string {
	decimal, same := "DecimalText.decimal", ""
	if writesNumbers(model) {
		decimal, same = "Vergo.decimal", "  simp only [same_decimal]\n"
	}
	release := numberRelease(p)
	if ns != "" && release != "" && p.Function == "FormatInt" {
		return fmt.Sprintf(`theorem _root_%[1]s.written : ∀ i : Int, -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 → ∀ f : Nat, 21 ≤ f → _root_%[1]s.implementation i f = .done (%[2]s i) := by
%[3]s  decimal_%[4]s 64 _root_%[1]s
`, ns, decimal, same, release)
	}
	if ns != "" && release != "" {
		return fmt.Sprintf(`theorem _root_%[1]s.written : ∀ (dst : List (BitVec 8)) (i : BitVec 64), (0 : Int) ≤ 0 → ∀ f : Nat, 21 ≤ f → _root_%[1]s.implementation dst i f = .done (dst ++ %[2]s i.toNat) := by
%[3]s  appended_%[4]s 64 _root_%[1]s
`, ns, decimal, same, release)
	}
	var out strings.Builder
	for i, c := range p.Callees {
		out.WriteString(numberFactsFor(c, ns+"."+core.CalleeNamespace(i), model))
	}
	if ns != "" && p.Function == "AppendInt" && len(p.Callees) == 1 && p.Callees[0].Function == "AppendUint" && numberRelease(p.Callees[0]) != "" {
		fmt.Fprintf(&out, `theorem _root_%[1]s.written : ∀ (dst : List (BitVec 8)) (i : Int), -9223372036854775808 ≤ i ∧ i ≤ 9223372036854775807 → ∀ f : Nat, 21 ≤ f → _root_%[1]s.implementation dst i f = .done (dst ++ %[2]s i) := by
%[3]s  appended_sign _root_%[1]s _root_%[1]s.%[4]s.written
`, ns, decimal, same, core.CalleeNamespace(0))
	}
	return out.String()
}

// numberRelease returns the Go release whose way to write a number p has. It is
// empty if p does not write a number in a way that Vergo knows.
func numberRelease(p *core.Program) string {
	if p.Bits != 64 || p.Function != "FormatInt" && p.Function != "AppendUint" || !strings.HasSuffix(p.Package, "strconv") {
		return ""
	}
	var callees []string
	for _, c := range p.Callees {
		callees = append(callees, c.Function)
	}
	for _, w := range numberWriters {
		if slices.Equal(callees, w.callees) {
			return w.release
		}
	}
	return ""
}
