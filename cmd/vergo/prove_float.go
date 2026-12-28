package main

import (
	_ "embed"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_float.lean
var ruleFloat string

//go:embed rule_float_width.lean
var ruleFloatWidth string

//go:embed rule_float_whole.lean
var ruleFloatWhole string

//go:embed rule_float_whole_links.lean
var ruleFloatWholeLinks string

//go:embed rule_float_convert.lean
var ruleFloatConvert string

//go:embed rule_float_links.lean
var ruleFloatLinks string

//go:embed rule_float_steps.lean
var ruleFloatSteps string

// floatWidth is one of Go's two floating-point types.
type floatWidth struct {
	bits           int
	sign, inf, one uint64
	module         *proofLibrary
}

func (w floatWidth) fill(template string) string {
	return strings.NewReplacer("WIDTH", fmt.Sprint(w.bits), "SIGN", fmt.Sprint(w.sign),
		"EXACT", fmt.Sprint(map[int]uint64{32: 1<<24 - 1, 64: 1<<53 - 1}[w.bits]), "INF", fmt.Sprint(w.inf), "ONE", fmt.Sprint(w.one), "OTHER", fmt.Sprint(96-w.bits)).Replace(template)
}

var floatWidths = []floatWidth{
	newFloatWidth(32, 1<<31, 0xff<<23, 127<<23),
	newFloatWidth(64, 1<<63, 0x7ff<<52, 1023<<52),
}

func newFloatWidth(bits int, sign, inf, one uint64) floatWidth {
	w := floatWidth{bits: bits, sign: sign, inf: inf, one: one}
	w.module = generatedLibrary(fmt.Sprintf("RuleFloat%d", bits), func() string {
		source := "import RuleFloat\n" + w.fill(ruleFloatWidth)
		if bits == 64 { // math.Floor and the like are for float64 only.
			source += ruleFloatWhole
		}
		return source
	}, floatModule)
	return w
}

// floatModule holds the facts for any width and the steps that use them. Each
// module about floating-point numbers takes longer to compile than most rules
// take to prove, so a run compiles only those that it needs, once.
var floatModule = generatedLibrary("RuleFloat", func() string {
	return "import RuleArithmetic\n" + strings.ReplaceAll(core.FloatDefinitions(), "Vergo.Float", "RuleFloat.Float") + ruleFloat + ruleFloatSteps
}, arithmeticModule)

// convertModule holds the facts about converting one type to the other.
var convertModule = generatedLibrary("RuleFloatConvert", func() string {
	narrow, wide := floatWidths[0], floatWidths[1]
	source := "import RuleFloat32\nimport RuleFloat64\n"
	for _, c := range [][2]floatWidth{{narrow, wide}, {wide, narrow}} {
		source += strings.NewReplacer("FROMSIGN", fmt.Sprint(c[0].sign), "FROMINF", fmt.Sprint(c[0].inf), "FROM", fmt.Sprint(c[0].bits),
			"TOSIGN", fmt.Sprint(c[1].sign), "TOINF", fmt.Sprint(c[1].inf), "TO", fmt.Sprint(c[1].bits)).Replace(ruleFloatConvert)
	}
	return source
}, floatWidths[0].module, floatWidths[1].module)

// calculatesFloats reports whether a model calculates a floating-point number,
// by arithmetic or a conversion.
func calculatesFloats(model string) bool { return strings.Contains(model, core.FloatDefinitions()) }

// noFloats stops an attempt if the rule depends on a floating-point number. Code
// for integers can convert constants, or keep numbers of both kinds in a struct.
const noFloats = `open Lean Elab Tactic in
elab "no_floats" : tactic => withMainContext do
  if (← RuleArithmetic.allTerms).any fun e => e.isConst && [` + "`Vergo.Float, `Vergo.Float32, `Vergo.Float64].contains e.constName!.getPrefix" + ` then throwError "a float"

`

// floatProof splits a rule into its cases and uses the facts about rounded
// arithmetic in rule_float.lean. It also returns the modules it imports.
func floatProof(model, contract string) (string, libraries) {
	program := strings.Replace(model, core.FloatDefinitions(), "", 1)
	same, links, _ := strings.Cut(ruleFloatLinks, "-- What follows is repeated for each width.\n")
	var library libraries
	var imports, lemmas strings.Builder
	names := []string{"decide_eq_decide"}
	converts := strings.Contains(program, ".ofFloat")
	if converts {
		library = libraries{convertModule}
		imports.WriteString("import RuleFloatConvert\n")
	}
	for _, w := range floatWidths {
		if !converts && !strings.Contains(program, fmt.Sprintf("Vergo.Float%d.", w.bits)) {
			continue
		}
		library = append(library, w.module)
		fmt.Fprintf(&imports, "import RuleFloat%d\n", w.bits)
		lemmas.WriteString(w.fill(links))
		for _, op := range []string{"add", "mul", "div", "ofInt", "convert", "truncate", "fits", "rank", "nan"} {
			names = append(names, fmt.Sprintf("float%d_%s", w.bits, op))
		}
		if w.bits == 64 {
			lemmas.WriteString(ruleFloatWholeLinks)
			names = append(names, "float64_floor", "float64_ceil", "float64_trunc", "float64_round")
		}
	}
	if !slices.Contains(library.all(), arithmeticModule) {
		library = append(library, arithmeticModule)
	}
	proof := ruleProofWith(model, contract, "import RuleArithmetic\n"+imports.String()+same+noFloats+lemmas.String(), `  | attempt (
      (try simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte])
      no_floats
      (repeat' split_if) <;> (try simp only [`+caseResult(model, contract)+`, decide_eq_true_eq] at *) <;> settle)
  | attempt (
      simp only [`+strings.Join(names, ", ")+`]
`+splitCases(model, contract, "float_facts")+")\n")
	return proof, library
}
