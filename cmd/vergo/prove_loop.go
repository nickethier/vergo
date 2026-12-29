package main

import (
	_ "embed"
	"fmt"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_loop.lean
var ruleLoop string

//go:embed rule_maps.lean
var ruleMaps string

//go:embed rule_split.lean
var ruleSplit string

//go:embed rule_built.lean
var ruleBuilt string

//go:embed rule_fold.lean
var ruleFold string

//go:embed rule_nofold.lean
var ruleNoFold string

//go:embed rule_trim.lean
var ruleTrim string

//go:embed rule_notrim.lean
var ruleNoTrim string

//go:embed rule_rune.lean
var ruleRune string

//go:embed rule_text.lean
var ruleText string

//go:embed rule_sort.lean
var ruleSort string

//go:embed rule_nosort.lean
var ruleNoSort string

// textModule has what all proofs about texts share, splitModule what searches in
// a string return, runeModule how Go decodes a character, and sortModule what
// rules say about sorted slices.
var (
	textModule  = newLibrary("RuleText", &ruleText, arithmeticModule)
	splitModule = newLibrary("RuleSplit", &ruleSplit, arithmeticModule)
	runeModule  = newLibrary("RuleRune", &ruleRune, textModule)
	sortModule  = newLibrary("RuleSort", &ruleSort, arithmeticModule)
	mapsModule  = newLibrary("RuleMaps", &ruleMaps, arithmeticModule)
	builtModule = newLibrary("RuleBuilt", &ruleBuilt, textModule, splitModule)
)

// loopNeeds are the functions of which a proof about loops needs the results.
// The modules that know them take longer to compile than most proofs.
type loopNeeds struct{ fold, trim, sort bool }

var loopModules sync.Map // from loopNeeds to *proofLibrary

// module proves rules with loops, and knows these functions.
func (n loopNeeds) module() *proofLibrary {
	if m, ok := loopModules.Load(n); ok {
		return m.(*proofLibrary)
	}
	fold := newLibrary("RuleFold", &ruleNoFold, arithmeticModule)
	if n.fold {
		fold = newLibrary("RuleFold", &ruleFold, textModule)
	}
	trim := newLibrary("RuleTrim", &ruleNoTrim, arithmeticModule)
	if n.trim {
		trim = newLibrary("RuleTrim", &ruleTrim, runeModule)
	}
	sorts := newLibrary("RuleSort", &ruleNoSort, arithmeticModule)
	if n.sort {
		sorts = sortModule
	}
	m, _ := loopModules.LoadOrStore(n, newLibrary("RuleLoop", &ruleLoop, mapsModule, splitModule, fold, trim, builtModule, sorts))
	return m.(*proofLibrary)
}

// loopLibraries are what a proof of a rule with loops imports. They depend on
// the functions that p runs.
func loopLibraries(p *core.Program) libraries {
	needs := loopNeeds{runsStrings(p, "EqualFold"), runsStrings(p, "TrimSpace"), p.Sorts()}
	out := libraries{needs.module()}
	if numberFactsFor(p, "", "") != "" {
		out = append(out, numberModule)
	}
	if parsesDurations(p) {
		out = append(out, durationModule)
	}
	for _, l := range textLibraries {
		if slices.ContainsFunc(l.functions, func(name string) bool { return len(functionNamespaces(p, "", l.packages, name)) != 0 }) {
			out = append(out, l.library)
		}
	}
	return out
}

// runsStrings reports whether p runs the named function of package strings.
func runsStrings(p *core.Program, name string) bool {
	return p.Package == "strings" && p.Function == name ||
		slices.ContainsFunc(p.Callees, func(c *core.Program) bool { return runsStrings(c, name) })
}

// strings.Split makes room for len(s)+1 parts. That number wraps around for a
// string of the greatest length that an int can hold, so without a smaller
// limit no rule about it is true.
const (
	longestString          = "72057594037927935" // 1<<56 - 1
	shortStringsAssumption = "Strings are shorter than 2^56 bytes, which is far more than a computer can hold. Vergo assumes this only for rules that split strings, parse durations or decode parts of a URL, or that build text and have no proof for longer strings, because an int has to hold lengths such as len(s)+1."
)

// splitsStrings reports whether p runs the loop of strings.Split.
func splitsStrings(p *core.Program) bool {
	return p.Bits == 64 && (p.Package == "strings" && p.Function == "genSplit" || slices.ContainsFunc(p.Callees, splitsStrings))
}

// needsShortStrings reports whether no proof about p works for longer strings.
func needsShortStrings(p *core.Program, root core.RenderInterface) bool {
	return splitsStrings(p) || (parsesDurations(p) || decodesAddresses(p)) && slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasString(b.Value) })
}

// decodesAddresses reports whether p runs net/url's unescape, which reads up to two
// bytes past the end of the string to find out if they are there.
func decodesAddresses(p *core.Program) bool {
	return len(functionNamespaces(p, "", []string{"net/url"}, "unescape")) != 0
}

// hasString reports whether a rule's input holds a string.
func hasString(v core.RenderValue) bool {
	return v.GoType == "string" || v.Element != nil && hasString(*v.Element) ||
		slices.ContainsFunc(v.Fields, func(f core.RenderBinder) bool { return hasString(f.Value) })
}

// shortenStrings limits the length of each string in a rule's input.
func shortenStrings(v *core.RenderValue) {
	if v.GoType == "string" {
		v.Max = longestString
	}
	if v.Element != nil {
		shortenStrings(v.Element)
	}
	for i := range v.Fields {
		shortenStrings(&v.Fields[i].Value)
	}
}

// lengthLimits says which inputs of a rule its proof assumes to be shorter than
// an int can count, and whether it assumes timeOrderAssumption.
type lengthLimits struct{ strings, slices, times bool }

// In a list of flags, the number of a flag is 64 times an index, which wraps
// around for a slice that is almost as long as an int can count.
const (
	longestSlice          = longestString
	shortSlicesAssumption = "Slices have fewer than 2^56 elements, which is far more than a computer can hold. Vergo assumes this only for rules that have no proof for longer slices, because an int has to hold numbers such as len(xs)+1, and never for slices of empty structs, which take no memory."
)

// shiftedNumber finds the product of an int and a power of two, as in w<<6.
var shiftedNumber = regexp.MustCompile(`<<< \(\d+ : Nat\)\)\.toInt`)

// limitedLength finds a comparison of a length with a large constant, as in
// len(words) > 1<<20.
var limitedLength = regexp.MustCompile(`\.length : Int\) [<>≤≥] \(?\d{3,}`)

// calculatesLengths reports whether a limit for the length of slices could help
// to prove a rule: the code makes a list, or calculates with a length or with a
// number that an index can be, such as an offset into a message or into a list
// that a loop cuts.
func calculatesLengths(model string) bool {
	return (packsBytes(model) || cutsInside(model)) && strings.Contains(model, "BitVec.ofInt 64 (") || strings.Contains(model, "replicate") || strings.Contains(model, " * ") || strings.Contains(model, " <<< (") || addsToLength(model)
}

// addsToLength reports whether the code computes a sum with a length that can
// wrap around. A length minus a constant cannot.
func addsToLength(model string) bool {
	const wrap = "BitVec.ofInt 64 ("
	for {
		_, rest, ok := strings.Cut(model, wrap)
		if !ok {
			return false
		}
		model = rest
		depth := 1
		end := strings.IndexFunc(rest, func(c rune) bool {
			switch c {
			case '(':
				depth++
			case ')':
				depth--
			}
			return depth == 0
		})
		if end < 0 {
			return false
		}
		if sum := rest[:end]; !strings.HasPrefix(sum, "-") && strings.Contains(sum, " + ") && strings.Contains(sum, ".length") {
			return true
		}
	}
}

// takesMemory reports whether every value of a type takes at least one byte. It
// is false if that is not certain.
func takesMemory(v core.RenderValue) bool {
	switch {
	case len(v.Fields) != 0:
		return slices.ContainsFunc(v.Fields, func(f core.RenderBinder) bool { return takesMemory(f.Value) })
	case strings.HasPrefix(v.GoType, "["):
		// The length of an array is part of its type.
		return strings.HasPrefix(v.GoType, "[]") || v.Element != nil && v.Min != "0" && takesMemory(*v.Element)
	}
	return v.GoType == "string" || v.GoType == "bool" || v.Width != 0
}

// isLongSlice reports whether v is a slice that no computer can hold if it has
// 2^56 elements.
func isLongSlice(v core.RenderValue) bool {
	return strings.HasPrefix(v.GoType, "[]") && v.Element != nil && takesMemory(*v.Element)
}

// hasSlice reports whether shortenSlices limits something in a rule's input.
func hasSlice(v core.RenderValue) bool {
	return isLongSlice(v) || v.Element != nil && hasSlice(*v.Element) ||
		slices.ContainsFunc(v.Fields, func(f core.RenderBinder) bool { return hasSlice(f.Value) })
}

// shortenSlices limits the length of each slice in a rule's input whose elements
// take memory.
func shortenSlices(v *core.RenderValue) {
	if isLongSlice(*v) {
		v.Max = longestSlice
	}
	if v.Element != nil {
		shortenSlices(v.Element)
	}
	for i := range v.Fields {
		shortenSlices(&v.Fields[i].Value)
	}
}

// loopProof proves a rule that needs the results of loops, its own or those of
// functions that it calls. The search in rule_loop.lean reads the model itself.
// The proof first follows up to the given number of passes of the rule's own
// loop one by one, unless it is 0. If table is set, it then does so for the loops
// of the functions that it calls, since they can go over a slice from a table.
func loopProof(model string, passes int, table bool) string {
	attempt := ""
	if passes != 0 {
		names := append(modelDefinitions(model), "entry")
		if usesFloats(model) {
			names = append(names, floatDefinitions...)
		}
		attempt = strings.NewReplacer(
			"PASSES", fmt.Sprint(passes),
			"UNFOLD", strings.Join(names, ", "),
		).Replace(unrollProof)
	}
	if loops, results := calledLoops(model); passes != 0 && table && len(loops) != 0 {
		names := append(modelDefinitions(model), "RuleArithmetic.lookup_if")
		var runs, steps []string
		for _, scope := range loops {
			names = append(names, scope+"entry")
			runs = append(runs, "rw ["+scope+"run]")
			steps = append(steps, scope+"step")
		}
		attempt += strings.NewReplacer(
			"PASSES", fmt.Sprint(passes),
			"UNFOLD", strings.Join(names, ", "),
			"RUNS", strings.Join(runs, " | "),
			"STEPS", strings.Join(steps, ", "),
			"RESULTS", strings.Join(results, ", "),
		).Replace(tableProof)
	}
	return `import Contract
import RuleLoop
set_option linter.unusedSimpArgs false

-- The search has a smaller limit of its own.
set_option maxHeartbeats 4000000
-- Its tactics are long chains, and each step in a chain is one level deeper.
set_option maxRecDepth 2048

theorem proved : Contract := by
  unfold Contract
  intros
  first
` + attempt + `    | loop_rule
    | fail "` + noProof + `"
`
}

// calledLoops returns the namespaces, with a dot at the end, of the functions
// with a loop that a rule calls, and the definitions that read a call's result.
func calledLoops(model string) (loops, results []string) {
	var scope []string
	for _, m := range modelDeclaration.FindAllStringSubmatch(model, -1) {
		switch called := len(scope) != 0 && strings.HasPrefix(scope[0], "Callee"); {
		case m[1] == "namespace":
			scope = append(scope, m[2])
		case m[1] == "end":
			if len(scope) != 0 {
				scope = scope[:len(scope)-1]
			}
		case m[2] == "run" && called:
			loops = append(loops, strings.Join(scope, ".")+".")
		case resultName.MatchString(m[2]) && (called || len(scope) == 0):
			results = append(results, strings.Join(append(slices.Clone(scope), m[2]), "."))
		}
	}
	return loops, results
}

// resultName is the name of a definition that reads the result of a call.
var resultName = regexp.MustCompile(`^ran\d+$`)

// tableProof splits on the entry of a table that a key finds, and then follows
// the loops over the slices there.
const tableProof = `    | within 1000000 => (
        simp only [UNFOLD, List.lookup_nil]
        repeat' split_if
        all_goals refine ⟨PASSES, ?_⟩
        all_goals try subst_vars
        all_goals simp only [Option.getD_some, Option.getD_none]
        iterate PASSES all_goals (try (
          first | RUNS
          simp only [STEPS]
          simp (config := { decide := true }) only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt,
            Nat.reducePow, ↓reduceIte, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Nat.reduceAdd, Int.reduceToNat, Int.cast_ofNat_Int, Option.getD_some]
          repeat' split_if
          all_goals try simp only []))
        all_goals try simp only [RESULTS, Vergo.Run.bind, Step.done.injEq, decide_eq_true_eq]
        all_goals first | done | rfl | (settle; done) | (simp_all; done) | (grind; done))
`

// unrollProof follows a loop that a constant ends early, such as one over a
// fixed package variable or the extra arguments of a call. It needs no facts about the loop.
const unrollProof = `    | within 1000000 => (
        simp only [UNFOLD]
        repeat' split_if
        all_goals first
          | (refine ⟨0, ?_⟩; settle; done)
          | (exfalso; omega)
          | (
            refine ⟨PASSES, ?_⟩
            iterate PASSES all_goals (try (
              rw [run]
              simp only [step]
              simp (config := { decide := true }) only [Int.reduceAdd, Int.reduceNeg, BitVec.reduceOfInt, BitVec.reduceToInt,
                Nat.reducePow, ↓reduceIte, List.length_cons, List.length_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Nat.reduceAdd, Int.reduceToNat, Int.cast_ofNat_Int, Option.getD_some]
              repeat' split_if
              all_goals try simp only []))
            all_goals try subst_vars
            all_goals try simp only [Step.done.injEq, decide_eq_true_eq]
            all_goals first | done | rfl | (settle; done) | (simp_all; done) | (grind; done)))
`
