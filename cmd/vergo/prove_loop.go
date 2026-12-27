package main

import (
	_ "embed"
	"errors"
	"fmt"
	"regexp"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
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

// loopNeeds are the functions of which a proof about loops needs the results.
// The modules that know them take longer to compile than most proofs.
type loopNeeds struct{ fold, trim, sort bool }

var loopModules sync.Map // from loopNeeds to func() (check.Compiled, error)

// loopModuleFor returns the module that proves rules with loops and knows the
// functions that p runs.
func loopModuleFor(p *core.Program) func() (check.Compiled, error) {
	return loopModuleNamed(loopNeeds{runsStrings(p, "EqualFold"), runsStrings(p, "TrimSpace"), p.Sorts()})
}

func loopModuleNamed(needs loopNeeds) func() (check.Compiled, error) {
	module, _ := loopModules.LoadOrStore(needs, sync.OnceValues(needs.compile))
	return module.(func() (check.Compiled, error))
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

func (n loopNeeds) compile() (check.Compiled, error) {
	shared, err := textModule()
	if err != nil {
		return check.Compiled{}, err
	}
	choose := func(needed bool, full, empty string) string {
		if needed {
			return full
		}
		return empty
	}
	var modules [5]check.Compiled
	var errs [5]error
	var wg sync.WaitGroup
	wg.Go(func() { modules[0], errs[0] = splitModule() })
	wg.Go(func() {
		modules[1], errs[1] = check.CompileCached(check.Module{Name: "RuleFold", Source: choose(n.fold, ruleFold, ruleNoFold)}, shared)
	})
	wg.Go(func() {
		base := shared
		if n.trim {
			if base, errs[2] = runeModule(); errs[2] != nil {
				return
			}
		}
		modules[2], errs[2] = check.CompileCached(check.Module{Name: "RuleTrim", Source: choose(n.trim, ruleTrim, ruleNoTrim)}, base)
	})
	wg.Go(func() {
		modules[3], errs[3] = check.CompileCached(check.Module{Name: "RuleSort", Source: choose(n.sort, ruleSort, ruleNoSort)}, shared)
	})
	wg.Go(func() {
		modules[4], errs[4] = check.CompileCached(check.Module{Name: "RuleMaps", Source: ruleMaps}, shared)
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

// sortModule proves what rules without loops say about sorted slices.
var sortModule = sync.OnceValues(func() (check.Compiled, error) {
	arithmetic, err := arithmeticModule()
	if err != nil {
		return check.Compiled{}, err
	}
	return check.CompileCached(check.Module{Name: "RuleSort", Source: ruleSort}, arithmetic)
})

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
	shortStringsAssumption = "Strings are shorter than 2^56 bytes, which is far more than a computer can hold. Vergo assumes this only for rules that split strings or parse durations, or that build text and have no proof for longer strings, because an int has to hold lengths such as len(s)+1."
)

// splitsStrings reports whether p runs the loop of strings.Split.
func splitsStrings(p *core.Program) bool {
	return p.Bits == 64 && (p.Package == "strings" && p.Function == "genSplit" || slices.ContainsFunc(p.Callees, splitsStrings))
}

// needsShortStrings reports whether no proof about p works for longer strings.
func needsShortStrings(p *core.Program, root core.RenderInterface) bool {
	return splitsStrings(p) || parsesDurations(p) && slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasString(b.Value) })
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
