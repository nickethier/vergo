package main

import (
	"context"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"os/exec"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

//go:embed rule_proof.lean
var ruleProof string

//go:embed rule_arithmetic.lean
var ruleArithmetic string

// arithmeticModule is compiled once for a run, because Lean takes longer to
// compile it than to prove most rules.
var arithmeticModule = sync.OnceValues(func() (check.Compiled, error) {
	return check.Compile(check.Module{Name: "RuleArithmetic", Source: ruleArithmetic})
})

const (
	ruleProved   = "proved"
	ruleBroken   = "broken"
	ruleUnproved = "not_proved"
)

type provedReport struct {
	Platform string                `json:"platform"`
	Rules    []provedRule          `json:"rules"`
	Errors   []core.DiscoveryIssue `json:"errors,omitempty"`
}

type provedRule struct {
	Package  string        `json:"package"`
	Name     string        `json:"name"`
	Location core.Location `json:"location"`
	// Status is proved, broken (Failure has an input) or not_proved.
	Status  string       `json:"status"`
	Failure *try.Failure `json:"failure,omitempty"`
	// Reason says why there is no proof. Tried counts the inputs that ran
	// without finding a failure.
	Reason      *ruleReason    `json:"reason,omitempty"`
	Tried       int            `json:"tried,omitempty"`
	Warnings    []checkWarning `json:"warnings,omitempty"`
	Assumptions []string       `json:"assumptions,omitempty"`
}

type ruleReason struct {
	Code     string         `json:"code"`
	Message  string         `json:"message"`
	Location *core.Location `json:"location,omitempty"`
	Details  string         `json:"details,omitempty"`
}

// namesPackages tells the arguments of a rule run from target names, which
// contain no dots or slashes.
func namesPackages(args []string) bool {
	return slices.ContainsFunc(args, func(s string) bool {
		return s == "." || strings.Contains(s, "/") || strings.Contains(s, "...") || strings.HasPrefix(s, "-run") || strings.HasPrefix(s, "--run")
	})
}

func activePlatform() (string, error) {
	out, err := exec.Command("go", "env", "GOOS", "GOARCH").Output()
	if err != nil {
		return "", fmt.Errorf("go env: %w", err)
	}
	return strings.Join(strings.Fields(string(out)), "/"), nil
}

func verifyRules(root string, args []string) (any, string, error) {
	run, patterns, err := parseRuleArgs(flag.NewFlagSet("verify", flag.ContinueOnError), args)
	if err != nil {
		return nil, "", err
	}
	if _, _, err := leanIdentity(); err != nil {
		return nil, "", moduleError("lean_unavailable", fmt.Errorf("%w. To look for failing inputs without Lean, run vergo try", err))
	}
	found, constants, err := core.LoadRules(root, run, patterns...)
	report := provedReport{Rules: []provedRule{}, Errors: found.Errors}
	if text, err := checkRules(found, err); err != nil {
		for _, rule := range found.Rules {
			if rule.Status == core.RuleInvalid {
				issue := *rule.Issue
				issue.Message = rule.Name + ": " + issue.Message
				report.Errors = append(report.Errors, issue)
			}
		}
		return report, text, err
	}
	if len(found.Rules) == 0 {
		return report, noRules(run), nil
	}
	if report.Platform, err = activePlatform(); err != nil {
		return report, "", err
	}
	// A failing input is quicker to find than a proof, and much clearer than
	// a proof that does not work.
	tried, err := tryRules(root, found.Rules, constants, try.Options{Tries: 10000, Seed: 42, Budget: 5 * time.Second})
	if err != nil {
		return report, "", err
	}
	report.Rules = make([]provedRule, len(tried))
	var wg sync.WaitGroup
	slots := make(chan struct{}, min(4, max(1, runtime.NumCPU()-1)))
	var out strings.Builder
	for i, rule := range found.Rules {
		r := &report.Rules[i]
		*r = provedRule{Package: rule.Package, Name: rule.Name, Location: rule.Location}
		hung := tried[i].Status == try.Broken && tried[i].Failure.Hung
		if tried[i].Status == try.Broken && !(hung && rule.Status == core.RuleReady) {
			r.Status, r.Failure = ruleBroken, tried[i].Failure
			continue
		}
		if tried[i].Status == try.Passed {
			r.Tried = tried[i].Tried
		}
		wg.Go(func() {
			slots <- struct{}{}
			defer func() { <-slots }()
			r.prove(rule)
			if !hung {
				return
			}
			// A loop that only takes long still ends, and a proof says so.
			if r.Status == ruleProved {
				r.Warnings = append(r.Warnings, checkWarning{"rule_slow", fmt.Sprintf("%s did not finish within 5s. The proof says that it ends, not how soon.", tried[i].Call())})
			} else {
				*r = provedRule{Package: r.Package, Name: r.Name, Location: r.Location, Status: ruleBroken, Failure: tried[i].Failure}
			}
		})
	}
	wg.Wait()

	counts := map[string]int{}
	var assumptions []string
	pkg := ""
	for i, r := range report.Rules {
		counts[r.Status]++
		if r.Package != pkg {
			pkg = r.Package
			fmt.Fprintln(&out, pkg)
		}
		if r.Status == ruleBroken {
			writeTried(&out, tried[i])
		} else {
			r.write(&out)
		}
		for _, a := range r.Assumptions {
			// Lines about one input matter to tools. People need the general
			// ones, once.
			if !strings.HasPrefix(a, r.Package+"."+r.Name) && !slices.Contains(assumptions, a) {
				assumptions = append(assumptions, a)
			}
		}
	}
	text := strings.TrimRight(out.String(), "\n")
	out.Reset()
	fmt.Fprintf(&out, "%s\n\n%d proved, %d broken, %d not proved yet (%s)\n", text, counts[ruleProved], counts[ruleBroken], counts[ruleUnproved], report.Platform)
	if counts[ruleProved] != 0 {
		fmt.Fprintln(&out, "Proved means the rule holds for every input, according to Vergo's model of the code.")
	}
	for _, a := range assumptions {
		fmt.Fprintf(&out, "Assumes: %s\n", a)
	}
	switch {
	case counts[ruleBroken] != 0:
		return report, out.String(), moduleError("rule_broken", errors.New("some rules are broken"))
	case counts[ruleUnproved] != 0:
		return report, out.String(), moduleError("rule_not_proved", errors.New("some rules are not proved yet"))
	}
	return report, out.String(), nil
}

func (r *provedRule) write(out *strings.Builder) {
	if r.Status == ruleProved {
		fmt.Fprintf(out, "  proved   %s\n", r.Name)
	} else {
		at := r.Location
		if r.Reason.Location != nil {
			at = *r.Reason.Location
		}
		fmt.Fprintf(out, "  unproved %s\n           %s: %s\n", r.Name, scanLocation(at), r.Reason.Message)
		if r.Tried != 0 {
			fmt.Fprintf(out, "           No failing input in %d tries.\n", r.Tried)
		}
	}
	for _, w := range r.Warnings {
		fmt.Fprintf(out, "           Warning: %s\n", w.Message)
	}
}

func (r *provedRule) fail(code, message string, at *core.Location) {
	r.Status, r.Reason = ruleUnproved, &ruleReason{Code: code, Message: message, Location: at}
}

func (r *provedRule) prove(rule core.Rule) {
	if rule.Status != core.RuleReady {
		r.fail(rule.Issue.Code, "Vergo cannot model this yet: "+rule.Issue.Message, rule.Issue.Location)
		return
	}
	p := rule.Program
	model, interfaces, err := renderInterfaces([]*core.Program{p}, "auto", false)
	if err != nil {
		r.fail("unsupported_rule", "Vergo cannot model this yet: "+err.Error(), nil)
		return
	}
	root := interfaces.Functions[0]
	contract, err := ruleContract(root)
	if err != nil {
		r.fail("unsupported_rule", err.Error(), nil)
		return
	}
	quick, fallback := quickProof(model), &check.Fallback{After: noProof, Library: arithmeticModule}
	proof := ""
	if root.Adapter == "fuel-step" {
		// The quick proof knows nothing about loops.
		fallback.After, fallback.Library, proof = "", loopModule, loopProof(model, root)
	} else {
		proof = arithmeticProof(model)
	}
	fallback.Module = check.Module{Name: "Proof", Source: proofSource(proof, "")}
	ms, err := project(p.Bits, model, contract, quick, nil, false, agreementPaths(p)...)
	if err != nil {
		r.fail("check_error", err.Error(), nil)
		return
	}
	_, output, verdict, err := check.RunAndInspectGoRule(ms, fallback)
	if errors.Is(err, context.DeadlineExceeded) {
		r.fail("timeout", "Lean ran out of time on this rule. It may still be true.", nil)
		return
	}
	if err != nil {
		if strings.Contains(output, noProof) {
			r.fail("no_automatic_proof", "Vergo's automatic proofs do not settle this rule. It may still be true.", nil)
			return
		}
		// The author wrote none of the Lean, so its messages are of no use to
		// them. Tools still get the text.
		r.fail("check_error", "Vergo could not check this rule because of an error in Vergo itself. Add --json for the details to report.", nil)
		r.Reason.Details = shorten(err.Error() + "\n" + output)
		return
	}
	r.Status = ruleProved
	r.Assumptions = assumptionLines(nil, core.ModelAssumptions([]*core.Program{p}))
	warn := func(code, message string) { r.Warnings = append(r.Warnings, checkWarning{code, message}) }
	switch {
	case !rule.CallsCode:
		warn("rule_ignores_code", "This rule calls none of your code, so this proof says nothing about it.")
	case verdict == check.RuleAlwaysTrue:
		warn("rule_always_true", "This rule is true whatever the functions it calls do, so this proof says nothing about them.")
	}
	if rule.Wraps != nil {
		warn("rule_can_wrap", fmt.Sprintf("The arithmetic at %s can wrap around, in the same way as the code it checks. Compare without it if you can, as in n <= limit-used.", scanLocation(*rule.Wraps)))
	}
}

// ruleContract states that the rule returns true for every input of its Go
// types. A bound that is left out makes the statement stronger, never weaker.
func ruleContract(f core.RenderInterface) (string, error) {
	var result, fuel string
	switch f.Adapter {
	case "direct":
		result = "true"
	case "panic-outcome":
		result = ".done true"
	case "checked-option":
		result = "some true"
	case "fuel-step":
		// The model of a loop stops after as many passes as its fuel allows.
		// A rule that needs no more than some number of them ends.
		if len(f.Slots) == 0 || len(f.Binders) == 0 || f.Binders[len(f.Binders)-1].Name != "fuel" {
			return "", errors.New("Vergo has no automatic proof for this kind of loop yet")
		}
		result, fuel = ".done true", "∃ fuel, "
	default:
		return "", fmt.Errorf("Vergo has no automatic proof for this kind of rule yet (%s)", f.Adapter)
	}
	var binders, domain, names strings.Builder
	for _, b := range f.Binders {
		if b.Padding && b.Name == "fuel" && fuel != "" {
			names.WriteString(" fuel")
			continue
		}
		if b.Padding {
			return "", errors.New("Vergo has no automatic proof for this kind of rule yet (model-only inputs)")
		}
		fmt.Fprintf(&binders, " (%s : %s)", b.Name, b.Value.LeanType)
		names.WriteString(" " + b.Name)
		for _, d := range goDomain(b.Name, b.Value, 0) {
			fmt.Fprintf(&domain, "  (%s) →\n", d)
		}
	}
	return fmt.Sprintf("import Model\n\ndef Contract : Prop :=\n  ∀%s,\n%s  %simplementation%s = %s\n", &binders, &domain, fuel, &names, result), nil
}

// goDomain lists what the Go type of a value guarantees and its Lean type
// does not.
func goDomain(name string, v core.RenderValue, depth int) []string {
	var out []string
	switch {
	case len(v.Fields) != 0:
		for _, f := range v.Fields {
			out = append(out, goDomain(name+"."+f.Name, f.Value, depth)...)
		}
	case v.Element != nil:
		if strings.HasPrefix(v.LeanType, "List ") && v.Max != "" {
			out = append(out, fmt.Sprintf("(%s.length : Int) ≤ %s", name, v.Max))
		}
		x := fmt.Sprintf("vergo_x%d", depth)
		if inner := goDomain(x, *v.Element, depth+1); len(inner) != 0 {
			if len(inner) > 1 {
				// A quantifier inside one fact must not take in the next one.
				for i := range inner {
					inner[i] = "(" + inner[i] + ")"
				}
			}
			out = append(out, fmt.Sprintf("∀ %s ∈ %s, %s", x, name, strings.Join(inner, " ∧ ")))
		}
	case (v.LeanType == "Int" || v.LeanType == "Nat") && v.Min != "" && v.Max != "":
		out = append(out, fmt.Sprintf("%s ≤ %s ∧ %s ≤ %s", v.Min, name, name, v.Max))
	}
	return out
}

var modelDeclaration = regexp.MustCompile(`(?m)^(namespace|end|def|@\[[^\]]*\] def) +(\S+)`)

// modelDefinitions names the definitions of the modeled Go functions, for a
// proof to unfold.
func modelDefinitions(model string) []string {
	var scope, names []string
	for _, m := range modelDeclaration.FindAllStringSubmatch(model, -1) {
		switch {
		case m[1] == "namespace":
			scope = append(scope, m[2])
		case m[1] == "end":
			if len(scope) != 0 {
				scope = scope[:len(scope)-1]
			}
		case len(scope) != 0 && !strings.HasPrefix(scope[0], "Callee"):
		case m[2] == "implementation" || strings.HasPrefix(m[2], "block"):
			names = append(names, strings.Join(append(slices.Clone(scope), m[2]), "."))
		case len(scope) == 0 && m[2] == "indexLimit":
			names = append(names, m[2])
		}
	}
	return names
}

// Moving a call's result past an if keeps each case of a rule separate.
const outcomeLemmas = `theorem bind_done (x : α) (f : α → Vergo.Outcome β) : (Vergo.Outcome.done x).bind f = f x := rfl
theorem bind_panic (f : α → Vergo.Outcome β) : Vergo.Outcome.panic.bind f = .panic := rfl
theorem bind_ite {c : Prop} [Decidable c] (a b : Vergo.Outcome α) (f : α → Vergo.Outcome β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by split <;> rfl
`

// noProof is how a proof says that it found no error but did not succeed.
const noProof = "vergo: no automatic proof"

// quickProof settles most rules. It needs no other module.
func quickProof(model string) string {
	return ruleProofWith(model, "", "  | attempt (grind; done)\n")
}

// arithmeticProof splits a rule into its cases and uses the facts about
// products, quotients and bit masks in rule_arithmetic.lean.
func arithmeticProof(model string) string {
	result := "decide_eq_true_eq"
	if strings.Contains(model, "inductive Outcome") {
		result = "Vergo.Outcome.done.injEq"
	}
	return ruleProofWith(model, "import RuleArithmetic\n", `  | attempt (
      (try simp only [Nat.min_def, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Int.reduceLT, Int.reduceGT,
        Nat.reducePow, ↓reduceIte] at *)
      (repeat' split_if) <;> (try simp only [`+result+`] at *) <;> settle)
  | attempt (simp_all <;> grind; done)
`)
}

func ruleProofWith(model, imports, attempts string) string {
	names, lemmas := modelDefinitions(model), ""
	if strings.Contains(model, "def Outcome.bind") {
		names, lemmas = append(names, "bind_done", "bind_panic", "bind_ite"), outcomeLemmas
	}
	return strings.NewReplacer("DEFINITIONS", strings.Join(names, ", "), "OUTCOME\n", lemmas,
		"IMPORTS", imports, "ATTEMPTS", "  first\n"+attempts).Replace(ruleProof)
}
