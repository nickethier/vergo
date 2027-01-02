package main

import (
	_ "embed"
	"regexp"
	"slices"
	"strconv"
	"strings"
)

//go:embed rule_address_schemes.lean
var ruleAddressSchemes string

// textFrom tells where a text has another one, one byte after the other.
const textFrom = `
/-- A search for a text, one byte later. -/
theorem text_from (c : BitVec 8) (r t : List (BitVec 8)) (d : BitVec 8) :
    Vergo.indexText (c :: r) (d :: t) = if (d :: t).isPrefixOf (c :: r) then 0 else if Vergo.indexText r (d :: t) = -1 then -1 else Vergo.indexText r (d :: t) + 1 := by
  unfold Vergo.indexText
  rw [List.length_cons, List.range_succ_eq_map, List.find?_cons, List.drop_zero]
  by_cases h : (d :: t).isPrefixOf (c :: r)
  · rw [h]; rfl
  · rw [if_neg h, Bool.eq_false_iff.mpr h, List.find?_map]
    simp only [Function.comp_def, List.drop_succ_cons]
    cases (List.range (r.length + 1)).find? (fun i => (d :: t).isPrefixOf (r.drop i)) with
    | none => rfl
    | some i => simp
`

// joinedText is a constant in a model that has another text after it.
var joinedText = regexp.MustCompile(`\(\[((?:\d+, )*\d+)\] : List \(BitVec 8\)\) \+\+ `)

// joinsScheme reports whether the code puts a scheme in lower case, such as
// "https:", in front of another text.
func joinsScheme(model string) bool {
	return slices.ContainsFunc(joinedText.FindAllStringSubmatch(model, -1), func(m []string) bool {
		for i, c := range strings.Split(m[1], ", ") {
			n, _ := strconv.Atoi(c)
			if n < 'a' || n > 'z' {
				return n == ':' && i != 0
			}
		}
		return false
	})
}

var knownStarts = regexp.MustCompile(`(?m)^theorem _root_\.([\w.]+)\.starts `)

// schemeSteps is the attempt that goes through the code of a rule, and uses what
// the proof says about url.Parse in place of its code. It is empty for a proof
// without ruleAddressSchemes. The model has the definitions in names.
func schemeSteps(proof string, names []string) string {
	parsers := knownStarts.FindAllStringSubmatch(proof, -1)
	if len(parsers) == 0 {
		return ""
	}
	own := slices.DeleteFunc(slices.Clone(names), func(name string) bool {
		return slices.ContainsFunc(parsers, func(m []string) bool { return strings.HasPrefix(name, m[1]+".") })
	})
	if strings.Contains(proof, textFrom) {
		own = append(own, "text_from")
	}
	return "    | run_schemes [" + strings.Join(own, ", ") + "]\n"
}
