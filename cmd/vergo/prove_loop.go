package main

import (
	_ "embed"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_loop.lean
var ruleLoop string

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

// These modules prove rules with loops. Only some know what strings.EqualFold or
// strings.TrimSpace returns, and those take longer to compile.
var (
	loopModule     = sync.OnceValues(func() (check.Compiled, error) { return compileLoops(ruleNoFold, ruleNoTrim) })
	foldModule     = sync.OnceValues(func() (check.Compiled, error) { return compileLoops(ruleFold, ruleNoTrim) })
	trimModule     = sync.OnceValues(func() (check.Compiled, error) { return compileLoops(ruleNoFold, ruleTrim) })
	foldTrimModule = sync.OnceValues(func() (check.Compiled, error) { return compileLoops(ruleFold, ruleTrim) })
)

// loopModuleFor returns the module that knows the functions that p runs.
func loopModuleFor(p *core.Program) func() (check.Compiled, error) {
	fold, trim := runsStrings(p, "EqualFold"), runsStrings(p, "TrimSpace")
	switch {
	case fold && trim:
		return foldTrimModule
	case fold:
		return foldModule
	case trim:
		return trimModule
	}
	return loopModule
}

// textModule has what all proofs about texts share, and splitModule also what
// searches in a string return.
var (
	textModule = sync.OnceValues(func() (check.Compiled, error) {
		shared, err := arithmeticModule()
		if err != nil {
			return check.Compiled{}, err
		}
		return check.CompileCached(check.Module{Name: "RuleText", Source: ruleText}, shared)
	})
	splitModule = sync.OnceValues(func() (check.Compiled, error) {
		shared, err := textModule()
		if err != nil {
			return check.Compiled{}, err
		}
		return check.CompileCached(check.Module{Name: "RuleSplit", Source: ruleSplit}, shared)
	})
)

// runeModule knows how Go decodes a character.
var runeModule = sync.OnceValues(func() (check.Compiled, error) {
	shared, err := textModule()
	if err != nil {
		return check.Compiled{}, err
	}
	return check.CompileCached(check.Module{Name: "RuleRune", Source: ruleRune}, shared)
})

func compileLoops(fold, trim string) (check.Compiled, error) {
	shared, err := textModule()
	if err != nil {
		return check.Compiled{}, err
	}
	var modules [3]check.Compiled
	var errs [3]error
	var wg sync.WaitGroup
	wg.Go(func() { modules[0], errs[0] = splitModule() })
	wg.Go(func() {
		modules[1], errs[1] = check.CompileCached(check.Module{Name: "RuleFold", Source: fold}, shared)
	})
	wg.Go(func() {
		base := shared
		if trim == ruleTrim {
			if base, errs[2] = runeModule(); errs[2] != nil {
				return
			}
		}
		modules[2], errs[2] = check.CompileCached(check.Module{Name: "RuleTrim", Source: trim}, base)
	})
	wg.Wait()
	if err := errors.Join(errs[:]...); err != nil {
		return check.Compiled{}, err
	}
	built, err := check.CompileCached(check.Module{Name: "RuleBuilt", Source: ruleBuilt}, modules[0])
	if err != nil {
		return check.Compiled{}, err
	}
	return check.CompileCached(check.Module{Name: "RuleLoop", Source: ruleLoop}, append(modules[:], built)...)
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
	shortStringsAssumption = "Strings are shorter than 2^56 bytes, which is far more than a computer can hold. Vergo assumes this only for rules that split strings, because strings.Split computes len(s)+1."
)

// splitsStrings reports whether p runs the loop of strings.Split.
func splitsStrings(p *core.Program) bool {
	return p.Bits == 64 && (p.Package == "strings" && p.Function == "genSplit" || slices.ContainsFunc(p.Callees, splitsStrings))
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

// loopProof proves a rule that needs the results of loops, its own or those of
// functions that it calls. The search in rule_loop.lean reads the model itself.
// The proof first follows up to the given number of passes of the rule's own
// loop one by one, unless it is 0.
func loopProof(model string, passes int) string {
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
	return `import Contract
import RuleLoop
set_option linter.unusedSimpArgs false

-- The search has a smaller limit of its own.
set_option maxHeartbeats 4000000

theorem proved : Contract := by
  unfold Contract
  intros
  first
` + attempt + `    | loop_rule
    | fail "` + noProof + `"
`
}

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
