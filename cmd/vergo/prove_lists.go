package main

import (
	_ "embed"
	"fmt"
	"regexp"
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
	if !comparesLists(model) || !strings.Contains(proof, " loop_rule\n") {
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
const timeOrderAssumption = "For all input times a, b and c, if a is not after b and b is not after c, then a is not after c."
const timeOrderWarning = "This proof assumes that the input times have one order (time_order). Go uses monotonic readings when both times have them and wall time otherwise. Mixing times with and without monotonic readings can break this order even when the clock never moves backwards."

// timeInputs tracks whether a premise about triples can matter without
// inspecting the spelling of the Lean list. Maps do not contribute times.
type timeInputs struct {
	list       string
	singletons int
	variable   bool
}

func (t timeInputs) canOrder() bool { return t.variable || t.singletons >= 3 }

func inputTimes(name string, v core.RenderValue, depth int) timeInputs {
	switch {
	case v.Valid == "Vergo.Time.Valid":
		return timeInputs{list: "[" + name + "]", singletons: 1}
	case v.Element != nil && strings.HasPrefix(v.LeanType, "List "):
		if v.Element.Valid == "Vergo.Time.Valid" {
			return timeInputs{list: name, variable: true}
		}
		x := fmt.Sprintf("vergo_t%d", depth)
		if inner := inputTimes(x, *v.Element, depth+1); inner.list != "" {
			return timeInputs{list: fmt.Sprintf("(%s.flatMap fun %s => %s)", name, x, inner.list), variable: true}
		}
	case !v.Linked:
		return joinTimes(v.Fields, name+".", depth)
	}
	return timeInputs{}
}

func joinTimes(binders []core.RenderBinder, prefix string, depth int) timeInputs {
	var all []string
	var out timeInputs
	for _, b := range binders {
		if b.Padding {
			continue
		}
		if t := inputTimes(prefix+b.Name, b.Value, depth); t.list != "" {
			all = append(all, t.list)
			out.singletons += t.singletons
			out.variable = out.variable || t.variable
		}
	}
	out.list = strings.Join(all, " ++ ")
	return out
}

func comparesTimes(model string, root core.RenderInterface) bool {
	return root.Adapter == "fuel-step" && comparesLists(model) && strings.Contains(model, "Vergo.Time.compare ") && joinTimes(root.Binders, "", 0).canOrder()
}

// timePremise ranges only over the input times, never values read from the clock.
func timePremise(times string) string {
	return fmt.Sprintf(`∀ vergo_a ∈ (%[1]s), ∀ vergo_b ∈ (%[1]s), ∀ vergo_c ∈ (%[1]s), Vergo.Time.compare vergo_a vergo_b ≤ 0 →
    Vergo.Time.compare vergo_b vergo_c ≤ 0 → Vergo.Time.compare vergo_a vergo_c ≤ 0`, times)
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
