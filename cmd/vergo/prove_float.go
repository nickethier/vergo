package main

import (
	_ "embed"
	"fmt"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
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
	module         func() (check.Compiled, error)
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
	w.module = sync.OnceValues(func() (check.Compiled, error) {
		facts, err := floatModule()
		if err != nil {
			return check.Compiled{}, err
		}
		source := "import RuleFloat\n" + w.fill(ruleFloatWidth)
		if bits == 64 { // math.Floor and the like are for float64 only.
			source += ruleFloatWhole
		}
		return check.CompileCached(check.Module{Name: fmt.Sprintf("RuleFloat%d", bits), Source: source}, facts)
	})
	return w
}

// floatModule holds the facts for any width and the steps that use them. Each
// module about floating-point numbers takes longer to compile than most rules
// take to prove, so a run compiles only those that it needs, once.
var floatModule = sync.OnceValues(func() (check.Compiled, error) {
	arithmetic, err := arithmeticModule()
	if err != nil {
		return check.Compiled{}, err
	}
	definitions := strings.ReplaceAll(core.FloatDefinitions(), "Vergo.Float", "RuleFloat.Float")
	return check.CompileCached(check.Module{Name: "RuleFloat", Source: "import RuleArithmetic\n" + definitions + ruleFloat + ruleFloatSteps}, arithmetic)
})

// convertModule holds the facts about converting one type to the other.
var convertModule = sync.OnceValues(func() (check.Compiled, error) {
	narrow, wide := floatWidths[0], floatWidths[1]
	var out check.Compiled
	source := "import RuleFloat32\nimport RuleFloat64\n"
	for _, w := range floatWidths {
		m, err := w.module()
		if err != nil {
			return check.Compiled{}, err
		}
		out = out.With(m)
	}
	for _, c := range [][2]floatWidth{{narrow, wide}, {wide, narrow}} {
		source += strings.NewReplacer("FROMSIGN", fmt.Sprint(c[0].sign), "FROMINF", fmt.Sprint(c[0].inf), "FROM", fmt.Sprint(c[0].bits),
			"TOSIGN", fmt.Sprint(c[1].sign), "TOINF", fmt.Sprint(c[1].inf), "TO", fmt.Sprint(c[1].bits)).Replace(ruleFloatConvert)
	}
	return check.CompileCached(check.Module{Name: "RuleFloatConvert", Source: source}, out)
})

// calculatesFloats reports whether a model calculates a floating-point number,
// by arithmetic or a conversion.
func calculatesFloats(model string) bool { return strings.Contains(model, core.FloatDefinitions()) }

// floatProof splits a rule into its cases and uses the facts about rounded
// arithmetic in rule_float.lean. It also returns the modules it imports.
func floatProof(model, contract string) (string, func() (check.Compiled, error)) {
	program := strings.Replace(model, core.FloatDefinitions(), "", 1)
	same, links, _ := strings.Cut(ruleFloatLinks, "-- What follows is repeated for each width.\n")
	var used []floatWidth
	var imports, lemmas strings.Builder
	names := []string{"decide_eq_decide"}
	converts := strings.Contains(program, ".ofFloat")
	if converts {
		imports.WriteString("import RuleFloatConvert\n")
	}
	for _, w := range floatWidths {
		if !converts && !strings.Contains(program, fmt.Sprintf("Vergo.Float%d.", w.bits)) {
			continue
		}
		used = append(used, w)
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
	proof := ruleProofWith(model, contract, imports.String()+same+lemmas.String(), `  | attempt (
      simp only [`+strings.Join(names, ", ")+`]
`+splitCases(model, contract, "float_facts")+")\n")
	return proof, func() (check.Compiled, error) {
		if converts {
			return convertModule()
		}
		var out check.Compiled
		for _, w := range used {
			m, err := w.module()
			if err != nil {
				return check.Compiled{}, err
			}
			out = out.With(m)
		}
		return out, nil
	}
}
