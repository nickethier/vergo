package main

import (
	_ "embed"
	"fmt"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_lists.lean
var ruleLists string

// listsModule follows a rule past the loops over lists that it calls, and knows
// for each such loop what holds at every place of the list.
var listsModule = newLibrary("RuleLists", &ruleLists, arithmeticModule)

var (
	// loopPass finds what a loop does in one pass: its inputs and its code.
	loopPass = regexp.MustCompile(`(?m)^def step (.*)\n(.*)`)
	// middlePlace finds half of a number, as in a binary search.
	middlePlace = regexp.MustCompile(`>>> \(1 : Nat\)|\(Int\.tdiv [^\n]* 2\)`)
	// keptElement finds the next pass after an element was added to the result.
	keptElement = regexp.MustCompile(`\(\.next [^\n]*\+\+ \(?\[`)
)

// comparesLists reports whether withLists could help: the rule calls a binary
// search, or a loop that keeps elements of a list and another loop. It knows
// nothing about texts.
func comparesLists(model string) bool {
	loops, searches, keeps := 0, false, false
	for _, m := range loopPass.FindAllStringSubmatch(model, -1) {
		inputs, code := m[1], m[2]
		if strings.Contains(inputs, "List (BitVec 8)") {
			return false
		}
		if !strings.Contains(inputs, " : List (") {
			continue
		}
		loops++
		searches = searches || middlePlace.MatchString(code)
		keeps = keeps || keptElement.MatchString(code)
	}
	return searches || keeps && loops > 1
}

// withLists adds an attempt that uses what holds at every place of a list after
// a loop. It fails fast on loops of another kind.
func withLists(model, proof string, library libraries) (string, libraries) {
	if !comparesLists(model) || !strings.Contains(proof, "    | loop_rule\n") {
		return proof, library
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\nimport RuleLists\n", 1)
	// An attempt that can fail must not leave work for later.
	proof = strings.Replace(proof, "\ntheorem proved ", "\nset_option Elab.async false\n\ntheorem proved ", 1)
	proof = strings.Replace(proof, "\n  first\n", "\n  first\n    | within 600000 => list_rule\n", 1)
	return proof, append(library[:len(library):len(library)], listsModule)
}

// Go compares two times by their readings of the monotonic clock if both have
// one, and otherwise by the wall clock. In a list with both kinds, a can then be
// before b and b before c, but c before a. A sorted list says nothing about its
// other elements then, and a binary search in it can miss one.
const timeOrderAssumption = "The times in the input have one order: if a is not after b and b is not after c, then a is not after c. Go compares two times by their monotonic clock readings if both have one, and otherwise by the wall clock. So this can only be wrong if some of the times have such a reading, others do not, and the two clocks put two times in a different order, for example because the wall clock was changed in between. Vergo assumes this only for rules that have no proof without it."

// inputTimes writes the list of all times in an input in Lean, or "" if there
// are none. It leaves out those in maps.
func inputTimes(name string, v core.RenderValue, depth int) string {
	switch {
	case v.Valid == "Vergo.Time.Valid":
		return "[" + name + "]"
	case v.Element != nil && strings.HasPrefix(v.LeanType, "List "):
		if v.Element.Valid == "Vergo.Time.Valid" {
			return name
		}
		x := fmt.Sprintf("vergo_t%d", depth)
		if inner := inputTimes(x, *v.Element, depth+1); inner != "" {
			return fmt.Sprintf("(%s.flatMap fun %s => %s)", name, x, inner)
		}
	case !v.Linked:
		return joinTimes(v.Fields, name+".", depth)
	}
	return ""
}

func joinTimes(binders []core.RenderBinder, prefix string, depth int) string {
	var all []string
	for _, b := range binders {
		if times := inputTimes(prefix+b.Name, b.Value, depth); times != "" {
			all = append(all, times)
		}
	}
	return strings.Join(all, " ++ ")
}

// comparesTimes reports whether an order of the input times could help to prove
// a rule. Two times always have one.
func comparesTimes(model string, root core.RenderInterface) bool {
	parts := strings.Split(joinTimes(root.Binders, "", 0), " ++ ")
	isList := func(s string) bool { return s != "" && s[0] != '[' }
	return comparesLists(model) && strings.Contains(model, "Vergo.Time.compare ") && (len(parts) > 2 || slices.ContainsFunc(parts, isList))
}

// orderTimes adds timeOrderAssumption about a rule's input to its contract.
func orderTimes(contract string, root core.RenderInterface) string {
	return strings.Replace(contract, "\n  ∃ fuel, ", strings.ReplaceAll(`
  (∀ vergo_a ∈ TIMES, ∀ vergo_b ∈ TIMES, ∀ vergo_c ∈ TIMES, Vergo.Time.compare vergo_a vergo_b ≤ 0 →
    Vergo.Time.compare vergo_b vergo_c ≤ 0 → Vergo.Time.compare vergo_a vergo_c ≤ 0) →
  ∃ fuel, `, "TIMES", "("+joinTimes(root.Binders, "", 0)+")"), 1)
}

// withoutTimes leaves out what each model with times has. It calculates a lot, but
// never with the length of a list.
func withoutTimes(model string) string {
	before, rest, found := strings.Cut(model, "\nnamespace Vergo.Time\n")
	_, after, ends := strings.Cut(rest, "\nend Vergo.Time\n")
	if !found || !ends {
		return model
	}
	return before + "\n" + after
}

func assumesTimeOrder(contract string) bool { return strings.Contains(contract, "vergo_a ∈ ") }
