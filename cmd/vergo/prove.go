package main

import (
	"context"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"io"
	"os/exec"
	"regexp"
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

//go:embed rule_bits.lean
var ruleBits string

var (
	arithmeticModule = newLibrary("RuleArithmetic", &ruleArithmetic)
	// bitsModule proves what rules say about shifts and masks.
	bitsModule = newLibrary("RuleBits", &ruleBits, arithmeticModule)
)

const (
	ruleProved   = "proved"
	ruleBroken   = "broken"
	ruleUnproved = "not_proved"
	ruleBlocked  = "blocked"
)

// ruleTimeLimit is how long Lean may spend on one rule, unless -timeout says
// otherwise. Most proofs take a few
// seconds, and the slowest in our benchmark takes about a minute.
const ruleTimeLimit = 2 * time.Minute

// addressTimeLimit is the same for a rule that runs url.Parse. Its model is so
// large that Lean needs more than a minute only to read it.
const addressTimeLimit = 5 * time.Minute

type provedReport struct {
	Library  libraryBuild          `json:"proof_library"`
	Platform string                `json:"platform"`
	Rules    []provedRule          `json:"rules"`
	Errors   []core.DiscoveryIssue `json:"errors,omitempty"`
}

type provedRule struct {
	Package  string        `json:"package"`
	Name     string        `json:"name"`
	Location core.Location `json:"location"`
	// Status is proved, broken (Failure has an input), not_proved, or blocked if
	// Vergo cannot model the rule or something it calls.
	Status  string       `json:"status"`
	Failure *try.Failure `json:"failure,omitempty"`
	// Reason says why there is no proof. Tried counts the inputs that ran
	// without finding a failure.
	Reason *ruleReason `json:"reason,omitempty"`
	Tried  int         `json:"tried,omitempty"`
	// Early counts those that ended at an early return true.
	Early       int            `json:"early_returns,omitempty"`
	Warnings    []checkWarning `json:"warnings,omitempty"`
	Assumptions []string       `json:"assumptions,omitempty"`
	// Variables are the package variables that the proof reads as constants.
	Variables []string `json:"package_variables,omitempty"`
	// LeanTime is the time that Lean spent on the rule, which counts towards the
	// time limit. Building the proof library does not. Seconds retains the rounded value.
	LeanTime time.Duration `json:"lean_ns,omitempty"`
	Seconds  float64       `json:"lean_seconds,omitempty"`
}

type ruleReason struct {
	Code     string         `json:"code"`
	Message  string         `json:"message"`
	Location *core.Location `json:"location,omitempty"`
	Details  string         `json:"details,omitempty"`
	// Step is the generated module that Lean was working on.
	Step string `json:"step,omitempty"`
}

// namesPackages tells the arguments of a rule run from target names, which
// contain no dots or slashes.
func namesPackages(args []string) bool {
	return slices.ContainsFunc(args, func(s string) bool {
		return s == "." || strings.Contains(s, "/") || strings.Contains(s, "...") || slices.ContainsFunc([]string{"-run", "--run", "-timeout", "--timeout", "-assumptions", "--assumptions"}, func(flag string) bool { return strings.HasPrefix(s, flag) })
	})
}

func activePlatform() (string, error) {
	out, err := exec.Command("go", "env", "GOOS", "GOARCH").Output()
	if err != nil {
		return "", fmt.Errorf("go env: %w", err)
	}
	return strings.Join(strings.Fields(string(out)), "/"), nil
}

// verifyRules proves the selected rules. It writes each result to live when it
// is ready, and returns the text that follows them. Without live, the returned
// text has everything, in the order of the source.
func verifyRules(root string, args []string, live io.Writer) (any, string, error) {
	f := flag.NewFlagSet("verify", flag.ContinueOnError)
	limit := f.Duration("timeout", ruleTimeLimit, "time that Lean spends on each rule")
	every := f.Bool("assumptions", false, "print every assumption in full")
	run, patterns, err := parseRuleArgs(f, args)
	if err != nil {
		return nil, "", err
	}
	if *limit <= 0 {
		return nil, "", moduleError("invalid_arguments", errors.New("-timeout must be positive"))
	}
	if _, _, err := leanIdentity(); err != nil {
		return nil, "", moduleError("lean_unavailable", fmt.Errorf("%w. To look for failing inputs without Lean, run vergo try", err))
	}
	given := false
	f.Visit(func(f *flag.Flag) { given = given || f.Name == "timeout" })
	limitOf := func(rule core.Rule) time.Duration {
		if !given && rule.Program != nil && parsesAddresses(rule.Program) {
			return addressTimeLimit
		}
		return *limit
	}
	progress := startProgress(live)
	stop := sync.OnceFunc(progress.stop)
	defer stop()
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
	progress.setTotal(len(found.Rules))
	rules := make([]provedRule, len(found.Rules))
	texts := make([]string, len(rules))
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	var wg sync.WaitGroup
	slots := make(chan struct{}, check.Parallel())
	// Lean needs a minute or more for the libraries if this version of Vergo has
	// not run here yet, so it starts now. Rules without loops may not need any.
	var early libraries
	for _, rule := range found.Rules {
		if rule.Status == core.RuleReady && rule.Program.Loops() {
			early = append(early, loopLibraries(rule.Program)...)
		}
	}
	var building sync.WaitGroup
	build := libraryProgress.measure()
	if len(early) != 0 {
		// A rule that needs a library reports an error in it.
		building.Go(func() { early.compile(ctx) })
	}
	// A failing input is quicker to find than a proof, and much clearer than
	// a proof that does not work.
	tryErr := tryPackages(root, found.Rules, constants, try.Options{Tries: 10000, Seed: 42, Budget: 5 * time.Second}, func(pkg string) {
		progress.setPhase("Trying the rules of " + pkg + " with many inputs")
	}, func(first int, tried []try.Result) {
		for i, result := range tried {
			i += first
			rule, r := found.Rules[i], &rules[i]
			*r = provedRule{Package: rule.Package, Name: rule.Name, Location: rule.Location}
			finish := func() {
				texts[i] = r.text(result)
				progress.result(r.Package, texts[i])
			}
			hung := result.Status == try.Broken && result.Failure.Hung
			if result.Status == try.Broken && !(hung && rule.Status == core.RuleReady) {
				r.Status, r.Failure = ruleBroken, result.Failure
				finish()
				continue
			}
			if result.Status == try.Passed || result.Status == try.BarelyTested {
				r.Tried, r.Early = result.Tried, result.Early
				if result.Message != "" {
					r.Warnings = append(r.Warnings, checkWarning{"rule_memory", result.Message})
				}
			}
			if rule.Status != core.RuleReady {
				r.block(rule)
				finish()
				continue
			}
			wg.Go(func() {
				select {
				case slots <- struct{}{}:
				case <-ctx.Done():
					return
				}
				defer func() { <-slots }()
				running := progress.begin(r.Name)
				waiting := false
				r.proveWithin(ctx, limitOf(rule), rule, func(step string) {
					// Other rules can go on while this one waits for the library.
					if step == check.LibraryStep {
						waiting = true
						<-slots
					} else if waiting {
						waiting = false
						slots <- struct{}{}
					}
					progress.step(running, step)
				})
				if waiting { // The library failed.
					slots <- struct{}{}
				}
				progress.end(running)
				if ctx.Err() != nil {
					return
				}
				defer finish()
				if !hung {
					return
				}
				// A loop that only takes long still ends, and a proof says so.
				if r.Status == ruleProved {
					r.Warnings = append(r.Warnings, checkWarning{"rule_slow", fmt.Sprintf("%s did not finish within 5s. The proof says that it ends, not how soon.", result.Call())})
				} else {
					*r = provedRule{Package: r.Package, Name: r.Name, Location: r.Location, Status: ruleBroken, Failure: result.Failure}
				}
			})
		}
	})
	if tryErr != nil {
		cancel()
	}
	wg.Wait()
	cancel()
	building.Wait()
	report.Library = build()
	stop()
	if tryErr != nil {
		return report, "", tryErr
	}
	report.Rules = rules

	var out strings.Builder
	counts := map[string]int{}
	var assumptions core.RuleAssumptions
	pkg := ""
	for i, r := range report.Rules {
		counts[r.Status]++
		if live == nil {
			if r.Package != pkg {
				pkg = r.Package
				fmt.Fprintln(&out, pkg)
			}
			out.WriteString(texts[i])
		}
		assumptions.Add(r.Package+"."+r.Name, r.Assumptions, r.Variables)
	}
	text := strings.TrimRight(out.String(), "\n")
	switch {
	case live == nil:
		text += "\n\n"
	case !progress.gap:
		text = "\n"
	}
	out.Reset()
	fmt.Fprintf(&out, "%s%d proved, %d broken, %d unproved, %d blocked (%s)\n", text, counts[ruleProved], counts[ruleBroken], counts[ruleUnproved], counts[ruleBlocked], report.Platform)
	if len(report.Library.Misses) > 0 {
		fmt.Fprintf(&out, "Proof library build took %.2fs outside rule time limits.\n", report.Library.Elapsed.Seconds())
	}
	if counts[ruleProved] != 0 {
		fmt.Fprintln(&out, "Proved means the rule holds for every input, according to Vergo's model of the code.")
	}
	lines := assumptions.Lines
	if *every {
		lines = assumptions.Full
	}
	for _, a := range lines() {
		fmt.Fprintf(&out, "Assumes: %s\n", a)
	}
	switch {
	case counts[ruleBroken] != 0:
		return report, out.String(), moduleError("rule_broken", errors.New("some rules are broken"))
	case counts[ruleUnproved]+counts[ruleBlocked] != 0:
		return report, out.String(), moduleError("rule_not_proved", errors.New("some rules are not proved yet"))
	}
	return report, out.String(), nil
}

// text describes a finished rule for people.
func (r *provedRule) text(tried try.Result) string {
	out := &strings.Builder{}
	switch r.Status {
	case ruleBroken:
		writeTried(out, tried)
		return out.String()
	case ruleProved:
		fmt.Fprintf(out, "  proved   %s\n", r.Name)
	default:
		status := "unproved"
		if r.Status == ruleBlocked {
			status = "blocked"
		}
		at := r.Location
		if r.Reason.Location != nil {
			at = *r.Reason.Location
		}
		fmt.Fprintf(out, "  %-8s %s\n           %s: %s\n", status, r.Name, scanLocation(at), r.Reason.Message)
		if r.Tried != 0 {
			fmt.Fprintf(out, "           %s\n", try.NoFailure(r.Tried, r.Early))
		}
	}
	for _, w := range r.Warnings {
		fmt.Fprintf(out, "           Warning: %s\n", w.Message)
	}
	return out.String()
}

func (r *provedRule) fail(code, message string, at *core.Location) {
	r.Status, r.Reason = ruleUnproved, &ruleReason{Code: code, Message: message, Location: at}
}

func (r *provedRule) block(rule core.Rule) {
	r.fail(rule.Issue.Code, "Vergo cannot model this yet: "+rule.Issue.Message, rule.Issue.Location)
	r.Status = ruleBlocked
}

// proveWithin tries to prove a rule. It gives up when Lean has spent the time
// limit on it, and calls step with the name of each module that Lean checks.
func (r *provedRule) proveWithin(ctx context.Context, limit time.Duration, rule core.Rule, step func(string)) {
	if rule.Status != core.RuleReady {
		r.block(rule)
		return
	}
	p := rule.Program
	model, interfaces, err := renderInterfaces([]*core.Program{p}, "auto", false)
	if err != nil {
		r.fail("unsupported_rule", "Vergo cannot model this yet: "+err.Error(), nil)
		r.Status = ruleBlocked
		return
	}
	var spent time.Duration
	r.proveModel(ctx, limit, rule, step, model, interfaces.Functions[0], initialRestrictions(p, interfaces.Functions[0]), &spent)
	r.LeanTime = spent
	r.Seconds = spent.Round(10 * time.Millisecond).Seconds()
}

// Setup and verification must plan the same initial proof.
func initialRestrictions(p *core.Program, root core.RenderInterface) ruleRestrictions {
	return ruleRestrictions{strings: needsShortStrings(p, root)}
}

// detailedProof returns the proof that follows the quick one, and the libraries
// that it imports.
func detailedProof(p *core.Program, model string, contract renderedContract, root core.RenderInterface) (string, libraries) {
	proof, library := detailedAttempts(p, model, contract, root)
	if contract.emitted.clock {
		proof = moreSteps.Replace(proof) // Each time has a monotonic reading or not.
	}
	return withTimes(model, proof, library)
}

func detailedAttempts(p *core.Program, model string, built renderedContract, root core.RenderInterface) (string, libraries) {
	contract := built.source
	switch {
	case root.Adapter == "fuel-step":
		proof := withNumbers(p, model, loopProof(model, p.FixedPasses(), p.ReadsTable()))
		longSlices := slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasSlice(b.Value) }) && !built.emitted.slices
		if longSlices && shiftedNumber.MatchString(model) && !limitedLength.MatchString(model) {
			// The number of a flag is 64 times an index, which wraps around in a
			// slice that is too long. Leave time for the attempt without those,
			// unless the rule is about shorter ones anyway.
			proof = strings.Replace(proof, "set_option maxHeartbeats 4000000\n", "set_option maxHeartbeats 500000\n", 1)
		}
		proof, library := withRecursion(model, withTexts(p, model, withAddresses(p, model, withDurations(p, proof))), loopLibraries(p))
		proof, library = withInside(p, model, proof, library, longSlices && calculatesLengths(model))
		if comparesTimes(model, root) && !built.emitted.times {
			// Leave time for the attempts with short slices and with an order of the
			// times.
			steps := "150000"
			if built.emitted.slices {
				steps = "100000"
			}
			proof = maxHeartbeats.ReplaceAllString(proof, "set_option maxHeartbeats "+steps+"\n")
		}
		proof, library = withSteps(model, contract, proof, library, true)
		return withLists(model, proof, library)
	case calculatesFloats(model):
		proof, library := floatProof(model, contract)
		return withSteps(model, contract, proof, library, false)
	}
	proof, library := arithmeticProof(model, contract)
	if searchesJoinedText(model) && !built.emitted.strings {
		// Such a rule often holds only for strings that are not too long. Leave
		// time for the second attempt, which assumes that.
		proof = strings.Replace(proof, "set_option maxHeartbeats 1000000\n", "set_option maxHeartbeats 400000\n", 1)
	}
	if packsBytes(model) && calculatesLengths(model) && slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasSlice(b.Value) }) && !built.emitted.slices {
		// An offset such as off+2 wraps around in a slice that is too long. Leave
		// time for the attempt without those.
		proof = strings.Replace(proof, "set_option maxHeartbeats 1000000\n", "set_option maxHeartbeats 200000\n", 1)
	}
	proof, library = withLinkedTypes(model, proof, library)
	proof, library = withWords(p, model, contract, proof, library)
	proof, library = withProducts(p, model, contract, proof, library)
	if p.HasLongBlock() {
		// Attempts that unfold all of it only cost time. If the rule needs short
		// texts, a second proof follows.
		proof = maxHeartbeats.ReplaceAllString(proof, "set_option maxHeartbeats 200000\n")
	}
	return withSteps(model, contract, proof, library, false)
}

var maxHeartbeats = regexp.MustCompile(`set_option maxHeartbeats \d+\n`)

// proveModel tries one set of input restrictions. Retries share the time
// budget, but each constructs its contract from the original input domain.
func (r *provedRule) proveModel(ctx context.Context, limit time.Duration, rule core.Rule, step func(string), model string, root core.RenderInterface, requested ruleRestrictions, spent *time.Duration) {
	p := rule.Program
	clock := clockTimes(p, model)
	built, err := ruleContract(root, requested, clock, p.JoinedTexts()...)
	if err != nil {
		r.fail("unsupported_rule", err.Error(), nil)
		return
	}
	contract := built.source
	quick, fallback := quickProof(model, contract), &check.Fallback{After: noProof}
	if root.Adapter == "fuel-step" || p.HasLongBlock() || passesReaders(model) {
		// The quick proof knows nothing about loops, and a long block or a reader
		// that goes through many calls takes all its steps.
		fallback.After = ""
	}
	proof, library := detailedProof(p, model, built, root)
	fallback.Library = func() (check.Compiled, error) { return library.compile(ctx) }
	fallback.Module = check.Module{Name: "Proof", Source: proofSource(proof, "")}
	ms, err := project(p.Bits, model, contract, quick, nil, false, agreementPaths(p)...)
	if err != nil {
		r.fail("check_error", err.Error(), nil)
		return
	}
	var at string
	_, output, verdict, err := check.RunAndInspectGoRule(ctx, ms, check.GoRuleOptions{Fallback: fallback, Limit: limit - *spent, Spent: spent, Step: func(module string) {
		at = module
		step(module)
	}})
	if at == check.LibraryStep && err != nil {
		// Its time does not count as time for the rule.
		r.fail("check_error", "Vergo could not build its proof library. Add --json for the details.", nil)
		r.Reason.Step = at
		r.Reason.Details = shorten(err.Error())
		return
	}
	if errors.Is(err, context.DeadlineExceeded) {
		r.fail("timeout", fmt.Sprintf("Lean %s when the limit of %s was over. The rule may still be true. A longer -timeout allows more time.", stepNames(at), shortDuration(limit)), nil)
		r.Reason.Step = at
		return
	}
	// Go panics if an int cannot hold the length of a text that it builds, and a
	// number such as len(xs)+1 can wrap. Most rules hold without these assumptions,
	// so there is another attempt with each of them only if there is no proof.
	again := func() bool {
		if *spent >= limit {
			return false
		}
		next, code := built.emitted, model
		if comparesTimes(model, root) {
			code = withoutTimes(model)
		}
		switch {
		case !next.clock && root.Adapter != "fuel-step" && len(clock.times) != 0:
			next.clock = true
		case !next.strings && p.BuildsText() && lengthensLists(model) && slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasString(b.Value) }):
			next.strings = true
		case !next.slices && p.Bits == 64 && calculatesLengths(code) && slices.ContainsFunc(root.Binders, func(b core.RenderBinder) bool { return hasSlice(b.Value) }):
			next.slices = true
		case !next.times && comparesTimes(model, root):
			next.times = true
		default:
			return false
		}
		r.proveModel(ctx, limit, rule, step, model, root, next, spent)
		return true
	}
	if err != nil && strings.Contains(output, check.StepLimit) {
		if at == "Proof" && again() {
			return
		}
		r.fail("step_limit", fmt.Sprintf("Lean %s when it had used all the steps that Vergo allows. The rule may still be true. More time would not help.", stepNames(at)), nil)
		r.Reason.Step = at
		return
	}
	if err != nil {
		if strings.Contains(output, noProof) || strings.Contains(output, check.KernelLimit) {
			if again() {
				return
			}
			message := "Vergo tried all its automatic proofs and none worked. The rule may still be true. More time would not help."
			if usesDates(model) {
				message += dateHint
			}
			r.fail("no_automatic_proof", message, nil)
			r.Reason.Step = at
			return
		}
		// The author wrote none of the Lean, so its messages are of no use to
		// them. Tools still get the text.
		r.fail("check_error", "Vergo could not check this rule because of an error in Vergo itself. Add --json for the details to report.", nil)
		r.Reason.Step = at
		r.Reason.Details = shorten(err.Error() + "\n" + output)
		return
	}
	r.Status = ruleProved
	assumptions := core.ModelAssumptions([]*core.Program{p})
	for _, k := range []string{core.MemoryRootsAssumptionKey, core.MemoryPairAssumptionKey, core.MemoryTripleAssumptionKey} {
		if assumptions[k] != "" {
			// The rest of the text explains the inputs of a contract, which the
			// author of a rule never sees.
			assumptions[k] = "Nothing else changes a struct behind a rule's pointer input while the rule runs."
		}
	}
	r.recordRestrictions(built.emitted, assumptions)
	r.Variables = p.PackageVariables()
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

// lengthensLists reports whether the code can make a text or list that is longer
// than its inputs. A copy of a text, as in the errors of strconv, is not, so a
// limit for the length of strings would not help.
func lengthensLists(model string) bool {
	return strings.Contains(model, " ++ ") || strings.Contains(model, "replicate") || strings.Contains(model, "decimal")
}

// stepNames says what Lean was doing with a generated module.
func stepNames(module string) string {
	switch module {
	case "Proof":
		return "was still looking for a proof"
	case "Audit":
		return "was still checking the proof"
	}
	return "was still checking the model of the code, before any proof,"
}

// ruleContract states that the rule returns true for every input of its Go
// types. A bound that is left out makes the statement stronger, never weaker.
// It leaves out inputs with which the rule joins a text that Go cannot make.
func ruleContract(f core.RenderInterface, requested ruleRestrictions, clock clockReadings, joined ...core.TextLength) (renderedContract, error) {
	var emitted ruleRestrictions
	limit := func(v core.RenderValue) string { return requested.bound(v, &emitted) }
	var result, helper, fuel string
	call := "implementation"
	if f.MemoryWidth() != 0 {
		if f.Adapter == "fuel-step" {
			return renderedContract{}, errors.New("Vergo has no automatic proof for a rule with both a loop and pointer inputs yet")
		}
		// A rule with pointer inputs also returns what they point to at the end.
		// Only its own result matters.
		cases := " : " + f.LeanResult + " → Bool\n  | .done r => r.1\n  | _ => false\n\n"
		if f.Adapter == "direct" {
			cases = " (r : " + f.LeanResult + ") : Bool := r.1\n\n"
		}
		helper = "def ruleHolds" + cases
		call = "ruleHolds (implementation"
	}
	switch f.Adapter {
	case core.MemoryOutcomeAdapter:
	case "direct":
		result = "true"
	case "panic-outcome":
		result = ".done true"
	case "checked-option":
		result = "some true"
	case "fuel-step":
		// The model of a loop stops after as many passes as its fuel allows.
		// A rule that needs no more than some number of them ends.
		if len(f.Binders) == 0 || f.Binders[len(f.Binders)-1].Name != "fuel" {
			return renderedContract{}, errors.New("Vergo has no automatic proof for this kind of loop yet")
		}
		result, fuel = ".done true", "∃ fuel, "
	default:
		return renderedContract{}, fmt.Errorf("Vergo has no automatic proof for this kind of rule yet (%s)", f.Adapter)
	}
	var binders, domain, names strings.Builder
	for _, b := range f.Binders {
		if b.Padding && b.Name == "fuel" && fuel != "" {
			names.WriteString(" fuel")
			continue
		}
		if b.Padding {
			return renderedContract{}, errors.New("Vergo has no automatic proof for this kind of rule yet (model-only inputs)")
		}
		fmt.Fprintf(&binders, " (%s : %s)", b.Name, b.Value.LeanType)
		names.WriteString(" " + b.Name)
		for _, d := range core.GoDomainWithLengths(b.Name, b.Value, 0, limit) {
			fmt.Fprintf(&domain, "  (%s) →\n", d)
		}
	}
	for _, d := range joinedDomain(f, joined, emitted.strings) {
		fmt.Fprintf(&domain, "  (%s) →\n", d)
	}
	if requested.times {
		times := joinTimes(f.Binders, "", 0)
		if fuel == "" || !times.canOrder() {
			return renderedContract{}, errors.New("time order needs a loop with at least three possible input times")
		}
		fmt.Fprintf(&domain, "  (%s) →\n", timePremise(times.list))
		emitted.times = true
	}
	if requested.clock && len(clock.times) != 0 {
		for _, d := range clock.premises() {
			fmt.Fprintf(&domain, "  (%s) →\n", d)
		}
		emitted.clock = true
	}
	if emitted != requested {
		return renderedContract{}, errors.New("requested length restriction has no matching input premise")
	}
	if helper != "" {
		names.WriteString(")")
		result = "true"
	}
	source := fmt.Sprintf("import Model\n\n%sdef Contract : Prop :=\n  ∀%s,\n%s  %s%s%s = %s\n", helper, &binders, &domain, fuel, call, &names, result)
	return renderedContract{source, emitted}, nil
}

// joinedDomain says that Go can make the texts that every run of a rule joins.
func joinedDomain(f core.RenderInterface, joined []core.TextLength, shortStrings bool) []string {
	inputs := slices.DeleteFunc(slices.Clone(f.Binders), func(b core.RenderBinder) bool { return b.Padding })
	var out []string
	for _, t := range joined {
		sum, limit := fmt.Sprint(t.Bytes), ""
		for _, x := range t.Texts {
			if f.MemoryWidth() != 0 || x.Input >= len(inputs) {
				return nil
			}
			name, v := inputs[x.Input].Name, inputs[x.Input].Value
			for _, i := range x.Fields {
				if i >= len(v.Fields) {
					return nil
				}
				name, v = name+"."+v.Fields[i].Name, v.Fields[i].Value
			}
			if v.GoType != "string" || v.Max == "" {
				return nil
			}
			sum, limit = sum+fmt.Sprintf(" + (%s.length : Int)", name), v.Max
			if shortStrings && aboveLimit(v.Max, longestString) {
				limit = longestString
			}
		}
		if limit != "" {
			out = append(out, sum+" ≤ "+limit)
		}
	}
	return out
}

var modelDeclaration = regexp.MustCompile(`(?m)^(namespace|end|def|@\[[^\]]*\] def) +(\S+)`)

// longText is the name of a long constant string.
var longText = regexp.MustCompile(`^text\d+$`)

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
		case m[2] == "implementation" || strings.HasPrefix(m[2], "block") || longText.MatchString(m[2]):
			names = append(names, strings.Join(append(slices.Clone(scope), m[2]), "."))
		case len(scope) == 0 && m[2] == "indexLimit":
			names = append(names, m[2])
		}
	}
	return names
}

// floatDefinitions are what a proof unfolds to turn comparisons of
// floating-point values into comparisons of their bits as numbers.
var floatDefinitions = []string{
	"Vergo.Float64.isNaN", "Vergo.Float64.lt", "Vergo.Float64.le", "Vergo.Float64.eq", "Vergo.Float64.neg",
	"Vergo.Float32.isNaN", "Vergo.Float32.lt", "Vergo.Float32.le", "Vergo.Float32.eq", "Vergo.Float32.neg",
	"Vergo.Float.isNaN", "Vergo.Float.lt", "Vergo.Float.le", "Vergo.Float.eq", "Vergo.Float.rank",
}

// floatOrders are the builtin min and max on floating-point values.
var floatOrders = []string{"Vergo.Float64.min", "Vergo.Float64.max", "Vergo.Float32.min", "Vergo.Float32.max"}

func ordersFloats(model string) bool { return strings.Contains(model, "Vergo.Float64\ndef min ") }

// floatNumbers are what a proof uses to calculate with those bits.
var floatNumbers = []string{"BitVec.ofNat_eq_ofNat", "BitVec.toNat_add", "BitVec.toNat_ofNat", "Nat.reducePow", "Nat.reduceMod", "Nat.reduceLT", "↓reduceIte"}

func usesFloats(model string) bool { return strings.Contains(model, "namespace Vergo.Float\n") }

// Moving a call's result past an if keeps each case of a rule separate.
const outcomeLemmas = `theorem bind_done (x : α) (f : α → Vergo.Outcome β) : (Vergo.Outcome.done x).bind f = f x := rfl
theorem bind_panic (f : α → Vergo.Outcome β) : Vergo.Outcome.panic.bind f = .panic := rfl
theorem bind_ite {c : Prop} [Decidable c] (a b : Vergo.Outcome α) (f : α → Vergo.Outcome β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by split <;> rfl
theorem ite_result {c : Prop} [Decidable c] (a b x : Vergo.Outcome α) :
    ((if c then a else b) = x) = (if c then a = x else b = x) := by split <;> rfl
`

const failureLemmas = `theorem bindOr_done (x : β) (f : β → α) (g : α) : (Vergo.Outcome.done x).bindOr f g = f x := rfl
theorem bindOr_panic (f : β → α) (g : α) : Vergo.Outcome.panic.bindOr f g = g := rfl
theorem bindOr_ite {c : Prop} [Decidable c] (a b : Vergo.Outcome β) (f : β → α) (g : α) :
    (if c then a else b).bindOr f g = if c then a.bindOr f g else b.bindOr f g := by split <;> rfl
`

const holdsLemma = `theorem holds_ite {c : Prop} [Decidable c] (a b) :
    ruleHolds (if c then a else b) = if c then ruleHolds a else ruleHolds b := by split <;> rfl
`

// noProof is how a proof says that it found no error but did not succeed.
const noProof = "vergo: no automatic proof"

// quickProof settles most rules. It needs no other module.
func quickProof(model, contract string) string {
	if chainsCalls(model) {
		return "import Contract\n\ntheorem proved : Contract := by\n  fail \"" + noProof + "\"\n"
	}
	if readsJoinedTexts(model) || usesTimes(model) {
		// These attempts can take minutes to fail. arithmeticProof has them last.
		return ruleProofWith(model, contract, "", "")
	}
	return ruleProofWith(model, contract, "", quickAttempts(model))
}

func quickAttempts(model string) string { return "  | attempt (grind; done)\n" + joinedTexts(model) }

// readsJoinedTexts reports whether the code joins texts and takes parts of texts.
func readsJoinedTexts(model string) bool {
	return strings.Contains(model, " ++ ") && (strings.Contains(model, ".take ") || strings.Contains(model, ".drop "))
}

// joinedTexts is an attempt for rules about texts that code puts together, such
// as keys. It removes the parts that two texts have in common.
func joinedTexts(model string) string {
	if !strings.Contains(model, " ++ ") {
		return ""
	}
	numbers := ""
	if writesNumbers(model) {
		numbers = "Vergo.decimal_inj, BitVec.toNat_inj, Int.natCast_inj, "
	}
	if padsNumbers(model) {
		numbers += "Vergo.zeroPadded_inj, Vergo.spacePadded_inj, Vergo.spaceFilled_inj, "
	}
	return `  | attempt (
      simp only [` + numbers + `List.append_cancel_left_eq, List.append_cancel_right_eq, List.take_left,
        Int.toNat_natCast, Int.toNat_zero, List.drop_zero, ne_eq] at *
      grind; done)
`
}

// movedElements is an attempt for rules about where an element is in a list that
// code puts together, such as the result of slices.Insert. It finds the part
// that each position belongs to, and compares positions instead of elements.
func movedElements(model, contract string) string {
	if !strings.Contains(model, "]?") {
		return ""
	}
	return `  | attempt (
      (try simp only [Int.toNat_zero, List.drop_zero] at *)
      (repeat' split_if) <;> (try simp only [List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil,
        List.getElem?_append, List.getElem?_drop, List.getElem?_take, List.getElem?_singleton, Option.getD_some, Option.getD_none,
        true_and, Nat.min_def, Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Int.reduceLT, Int.reduceGT, Nat.reducePow, ↓reduceIte] at *) <;>
      (repeat' split_if) <;> (try simp only [` + caseResult(model, contract) + `] at *) <;>
      first | settle | (apply decide_eq_true; congr 2; settle))
`
}

// writesNumbers reports whether the code formats a number with fmt.Sprintf.
func writesNumbers(model string) bool { return strings.Contains(model, "def decimal ") }

// padsNumbers reports whether it does so with a width.
func padsNumbers(model string) bool { return strings.Contains(model, "def zeroPadded ") }

// numberFacts tells grind that a number has at least one digit, and that
// different numbers have different texts.
const numberFacts = `theorem decimal_injective (m n : Int) (same : Vergo.decimal m = Vergo.decimal n) : m = n :=
  (Vergo.decimal_inj m n).mp same
grind_pattern Vergo.decimal_length => Vergo.decimal n
grind_pattern decimal_injective => Vergo.decimal m, Vergo.decimal n
`

// paddedFacts tells grind the same about numbers with a width.
func paddedFacts() string {
	var b strings.Builder
	for _, f := range []string{"zeroPadded", "spacePadded", "spaceFilled"} {
		fmt.Fprintf(&b, `theorem %[1]s_injective (width : Nat) (m n : Int) (same : Vergo.%[1]s width m = Vergo.%[1]s width n) : m = n :=
  (Vergo.%[1]s_inj width m n).mp same
grind_pattern Vergo.%[1]s_length => Vergo.%[1]s width n
grind_pattern %[1]s_injective => Vergo.%[1]s width m, Vergo.%[1]s width n
`, f)
	}
	return b.String()
}

// answerKinds are the functions that stand for what unknown code returns and
// whose results have a range that their type does not say.
var answerKinds = []string{"answerInt8", "answerInt16", "answerInt32", "answerInt64", "answerText"}

// answerListFacts tells grind about the slices that unknown code returns.
const answerListFacts = `grind_pattern Vergo.answerList_size => Vergo.answerList limit good key part
grind_pattern Vergo.answerList_range => x ∈ Vergo.answerList limit good key part
`

// arithmeticProof splits a rule into its cases and uses the facts about
// products, quotients and bit masks in rule_arithmetic.lean. For a rule with
// shifts or masks it also uses rule_bits.lean, first without splitting. It
// returns the modules that the proof imports, too.
func arithmeticProof(model, contract string) (string, libraries) {
	imports, first, settle, library := "import RuleArithmetic\n", "", "settle", libraries{arithmeticModule}
	if usesBits(model) {
		imports, library = imports+"import RuleBits\n", append(library, bitsModule)
		first, settle = "  | attempt ((try simp only ["+caseResult(model, contract)+"]); bits)\n", "first | omega | signed_shifts | bits | settle"
	}
	if sortsLists(model) {
		imports, library = imports+"import RuleSort\n", append(library, sortModule)
		first = sortedLists(model, contract) + first
	}
	if changesMaps(model) {
		first = changedMaps(model, contract, settle) + first
	}
	if strings.Contains(model, ".set ") {
		first = changedList(model, contract, settle) + first
	}
	if mixesNumbers(model) {
		first += `  | attempt (
      (try simp only [↓reduceIte, Nat.reduceLT] at *)
      (try open_structs)
      (repeat' split_if) <;> (try simp only [` + caseResult(model, contract) + `, decide_eq_true_eq, ne_eq] at *) <;> (try open_structs) <;> first | omega | mixed)
`
	}
	searches := ""
	if searchesText(model) {
		self := ""
		if strings.Contains(model, "def indexByte") {
			self = "Vergo.indexByte_self, "
		}
		if searchesJoinedText(model) {
			searches = `  | attempt (
      (try simp only [Vergo.indexByte_self, ge_iff_le, Int.toNat_natCast, List.take_length, Int.toNat_one, Int.toNat_zero, List.drop_zero] at *)
      (try cut_texts)
      simp only [index_joined, index_first, List.mem_append, List.mem_cons, true_or, or_true, if_true, Int.add_zero] at *
      (repeat' search_fact) <;> (try contradiction) <;> first
      | (simp_all; done)
      | (
        (try simp only [*, if_true, if_false, not_false_eq_true] at *)
        (try simp only [List.length_append, List.length_cons, List.length_nil] at *)
        (try simp (discharger := omega) only [word_fits] at *)
        (try cut_texts)
        (repeat' split_if) <;> (try simp only [` + caseResult(model, contract) + `, decide_eq_true_eq, ← List.length_eq_zero_iff] at *) <;> first | omega | (simp_all; done) | settle))
`
		}
		searches += `  | attempt (
      (try simp only [` + self + `ge_iff_le] at *)
      (repeat' search_fact) <;> (try contradiction) <;> (repeat' split_if) <;>
      (try simp only [` + caseResult(model, contract) + `, decide_eq_decide, List.length_take, List.length_drop] at *) <;> first | settle | (simp_all <;> grind; done))
`
	}
	cases, last := splitCases(model, contract, settle), ""
	if usesTimes(model) {
		first = timeCalls(model, cases) + first
	}
	if readsJoinedTexts(model) {
		last = quickAttempts(model) + movedElements(model, contract)
	}
	return ruleProofWith(model, contract, imports, first+searches+cutTexts(model, cases)+"  | attempt (\n"+cases+`)
  | attempt (simp_all <;> grind; done)
`+writtenLists(model, cases)+last), library
}

// sortsLists reports whether the modeled functions call a sort function of Go.
func sortsLists(model string) bool { return strings.Contains(model, "namespace Vergo.Sort\n") }

// sortedLists is an attempt for a rule about sorted slices. It first puts what
// is known about them in place of the comparison that sorts them.
func sortedLists(model, contract string) string {
	result := caseResult(model, contract) + ", decide_eq_true_eq"
	var floats string
	if usesFloats(model) {
		floats = `  | attempt (
      sort_float_start
      (try simp only [` + result + `] at *)
      (try add_facts)
      (repeat' split) <;> (try simp only [` + result + `] at *) <;> sort_float_finish)
`
	}
	return floats + `  | attempt (
      sort_start
      (try simp only [` + result + `] at *)
      (repeat' split_if) <;> (try simp only [` + result + `] at *) <;> sort_rule)
` + sortedParts(model, result)
}

// sortedParts is an attempt for a rule about a part of a sorted slice, such as
// the first ten elements. It reads the elements of the part in the whole slice.
func sortedParts(model, result string) string {
	if !strings.Contains(model, "List.take") && !strings.Contains(model, "List.drop") {
		return ""
	}
	return `  | attempt (
      sort_start
      (try simp only [Int.toNat_zero, List.drop_zero, List.getElem?_take, List.getElem?_drop, List.length_take, List.length_drop, Nat.min_def] at *)
      (try simp only [` + result + `] at *)
      (repeat' split_if) <;> (try simp only [` + result + `] at *) <;> sort_rule)
`
}

// cutTexts are attempts for a rule about how a joined text starts or ends, as
// with strings.HasSuffix and strings.TrimSuffix. The second one is for code that
// joins the text under a condition.
func cutTexts(model, cases string) string {
	if !readsJoinedTexts(model) {
		return ""
	}
	return `  | attempt (
      (try simp only [Int.toNat_zero, List.drop_zero] at *)
      cut_texts
` + cases + `)
  | attempt (
      (try simp only [Int.toNat_zero, List.drop_zero] at *)
      (repeat' split_if) <;> (try cut_texts) <;> (
` + cases + `))
`
}

var (
	writtenList = regexp.MustCompile(`\(\[[^\]]+\] : List`)
	// writtenValues is one with a value that is not a constant.
	writtenValues = regexp.MustCompile(`\(\[[^\]]*[A-Za-z][^\]]*\] : List`)
)

// writtenLookups looks up elements of a slice that a rule builds from single
// values, such as the input of a reader. Their positions are known, so a proof
// does this while it unfolds the functions. Later, each result that depends on an
// element would be there once for every way to get it.
var writtenLookups = []string{
	"List.length_cons", "List.length_nil", "List.getElem?_cons_zero", "List.getElem?_cons_succ", "Option.getD_some",
	"Int.toNat_zero", "Int.toNat_one", "Int.reduceToNat", "Nat.reduceAdd", "Int.reduceAdd", "Int.cast_ofNat_Int", "ge_iff_le",
	"Int.reduceLE", "Int.reduceLT", "Nat.reduceLT", "BitVec.reduceOfInt", "BitVec.reduceToInt", "ne_eq", "not_false_eq_true", "not_true_eq_false",
	"and_true", "true_and", "and_self", "Bool.true_eq_false", "Bool.false_eq_true", "Bool.not_true", "Bool.not_false", "reduceCtorEq", "↓reduceIte",
}

// writtenLists is an attempt for a rule with a slice of constants, such as a
// text. It looks the elements up before it splits the rule into cases.
func writtenLists(model, cases string) string {
	if !writtenList.MatchString(model) || writtenValues.MatchString(model) {
		return ""
	}
	bind := ""
	if strings.Contains(model, "def Outcome.bind") {
		bind = ", bind_done"
	}
	return "  | attempt (\n      simp only [" + strings.Join(writtenLookups, ", ") + bind + "]\n" + cases + ")\n"
}

// changedList is an attempt for rules about a list in which the code changes
// elements, or bits of them, such as a set of numbers. It looks up what each
// store left behind before it splits the rule into its cases.
func changedList(model, contract, settle string) string {
	result := caseResult(model, contract) + ", decide_eq_true_eq"
	if strings.Contains(model, "def Outcome.bind") {
		result = "ite_result, reduceCtorEq, " + result
	}
	if !usesBits(model) {
		return `  | attempt (
      (try simp only [` + result + `]) <;> (try read_stores) <;> (repeat' split_if) <;> (try simp only [` + result + `] at *) <;> settle)
`
	}
	return `  | attempt (
      (try simp only [` + result + `])
      (try read_stores) <;> (try single_bits) <;> (repeat' split_if) <;> (try simp only [` + result + `] at *) <;>
        (try plain_indexes at *) <;> (try single_bits at *) <;> first | contradiction | ` + strings.TrimPrefix(settle, "first | ") + `)
`
}

var bitOperation = regexp.MustCompile(` (&&&|\|\|\||\^\^\^|<<<|>>>) |~~~`)

var mapChange = regexp.MustCompile(`\.filter fun entry => | \+\+ |\) :: `)

// changesMaps reports whether the code may copy or change a map and look keys up.
func changesMaps(model string) bool {
	return strings.Contains(model, ".lookup ") && mapChange.MatchString(model)
}

// changedMaps is an attempt for rules about a map that the code copies or
// changes, such as the settings of a user over the default ones.
func changedMaps(model, contract, settle string) string {
	result := caseResult(model, contract) + ", decide_eq_true_eq"
	inner := ""
	if strings.Contains(model, "× (GoRecords.«HeldMap") {
		inner = `  | attempt (
      (try simp only [` + result + `])
      (repeat' first | open_inner_maps | split_if) <;> (try simp only [` + result + `] at *) <;> ` + settle + `)
`
	}
	return inner + `  | attempt (
      (try simp only [` + result + `])
      open_maps
      (try union_sizes)
      (repeat' split_if) <;> (try simp only [` + result + `] at *) <;> ` + settle + `)
`
}

// mixesNumbers reports whether the modeled functions combine numbers as a hash
// does, with an exclusive or or by joining shifted numbers.
func mixesNumbers(model string) bool {
	return strings.Contains(model, " ^^^ ") || strings.Contains(model, " ||| ") && strings.Contains(model, " <<< ")
}

// usesBits reports whether the modeled functions shift or combine bits.
func usesBits(model string) bool {
	_, functions, _ := strings.Cut(model, "\nend Vergo\n")
	return bitOperation.MatchString(functions)
}

// caseResult is the lemma that reads the result of a rule in one of its cases.
func caseResult(model, contract string) string {
	if !strings.Contains(contract, "def ruleHolds") {
		if strings.Contains(model, "inductive Outcome") {
			return "Vergo.Outcome.done.injEq"
		}
		if strings.Contains(contract, " = some true\n") {
			return "Option.some.injEq, reduceCtorEq"
		}
	}
	return "decide_eq_true_eq"
}

// splitCases splits a rule on each condition and runs settle in every case. It
// compares strings by their rank among the strings of the rule, because linear
// arithmetic can use that order to drop cases early.
func splitCases(model, contract, settle string) string {
	arrays := ""
	if strings.Contains(model, ".setIfInBounds") {
		arrays = ", Vector.getElem?_setIfInBounds, Vector.getElem?_replicate, Int.toNat_zero, Int.toNat_one, Int.reduceToNat, Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, Option.getD_some, reduceCtorEq"
	}
	deleted := ""
	if strings.Contains(model, "m.filter fun entry") {
		deleted = "      (try simp only [RuleArithmetic.look_filter, reduceIte] at *)\n"
	}
	called := ""
	if strings.Contains(model, "Option.elim ") {
		called = "Option.elim_some, Option.elim_none, "
	}
	return deleted + `      (try simp only [` + called + `List.length_drop, List.length_take, List.length_append, List.length_cons, List.length_nil,
        List.getElem?_append, List.getElem?_singleton, Option.getD_some, Option.getD_none, true_and, Nat.min_def,
        Nat.reduceLeDiff, Nat.reduceLT, Nat.reduceGT, Int.reduceLT, Int.reduceGT, Nat.reducePow, ↓reduceIte] at *)
      (try simp only [ne_eq, ite_not] at *)
      (try open_structs)
      (try rank_texts)
      (repeat' split_if) <;> (try simp only [` + caseResult(model, contract) + arrays + `] at *) <;> (try open_structs) <;> (try rank_texts) <;> ` + settle
}

func searchesText(model string) bool {
	return strings.Contains(model, "def indexByte") || strings.Contains(model, "def indexText")
}

// textFacts replaces a search for a longer text by what its result says about
// the string.
const textFacts = `open Lean Elab Tactic in
elab "text_fact" : tactic => do
  let terms ← RuleArithmetic.allTerms
  let some e := terms.find? (fun e => e.isAppOfArity ` + "``" + `Vergo.indexText 2)
    | throwError "no search"
  let (xs, ys) ← (← getMainGoal).withContext do
    return (← Term.exprToSyntax (e.getArg! 0), ← Term.exprToSyntax (e.getArg! 1))
  -- A search of a constant has a result that Lean can compute.
  evalTactic (← ` + "`" + `(tactic| first
  | simp only [show Vergo.indexText $xs $ys = -1 from by decide] at *
  | (
    rcases Vergo.indexText_spec $xs $ys with ⟨same, missing⟩ | ⟨i, same, inside, present, first, clean, whole⟩ <;>
    (try have clean := clean (by simp)) <;> (try clear first) <;>
    simp only [same, Int.toNat_natCast, Int.toNat_zero, List.drop_zero, List.length_cons, List.length_nil] at * <;> clear same)))
`

// byteFacts replaces a search for a byte in the same way.
const byteFacts = `open Lean Elab Tactic in
elab "byte_fact" : tactic => do
  let terms ← RuleArithmetic.allTerms
  let some e := terms.find? (fun e => e.isAppOfArity ` + "``" + `Vergo.indexByte 2 || e.isAppOfArity ` + "``" + `Vergo.countByte 2)
    | throwError "no search"
  let (xs, c) ← (← getMainGoal).withContext do
    return (← Term.exprToSyntax (e.getArg! 0), ← Term.exprToSyntax (e.getArg! 1))
  if e.isAppOf ` + "``" + `Vergo.indexByte then
    evalTactic (← ` + "`" + `(tactic| (
      rcases Vergo.indexByte_spec $xs $c with ⟨same, missing⟩ | ⟨i, same, inside, present, clean, whole⟩ <;>
      simp only [same, Int.toNat_natCast, Int.toNat_zero, List.drop_zero] at * <;> clear same)))
  else
    evalTactic (← ` + "`" + `(tactic| (
      rcases Vergo.countByte_spec $xs $c with ⟨same, missing⟩ | ⟨n, same, positive, most, present⟩ <;>
      simp only [same] at * <;> clear same)))
`

// joinedFacts say what a search for a byte finds in a text that is put together.
const joinedFacts = `theorem index_joined (xs ys : List (BitVec 8)) (c : BitVec 8) : Vergo.indexByte (xs ++ ys) c =
    if c ∈ xs then Vergo.indexByte xs c else if c ∈ ys then xs.length + Vergo.indexByte ys c else -1 := by
  have missing (zs : List (BitVec 8)) (h : c ∉ zs) : zs.findIdx? (· == c) = none := by
    rw [List.findIdx?_eq_none_iff]; intro x hx; simp only [beq_eq_false_iff_ne]; intro same; exact h (same ▸ hx)
  have found (zs : List (BitVec 8)) (h : c ∈ zs) : ∃ i, zs.findIdx? (· == c) = some i := by
    cases e : zs.findIdx? (· == c) with
    | none => have := List.findIdx?_eq_none_iff.mp e c h; simp at this
    | some i => exact ⟨i, rfl⟩
  simp only [Vergo.indexByte, List.findIdx?_append]
  by_cases h : c ∈ xs
  · obtain ⟨i, e⟩ := found xs h
    simp [h, e]
  · by_cases h' : c ∈ ys
    · obtain ⟨i, e⟩ := found ys h'
      simp [h, h', missing xs h, e]; omega
    · simp [h, h', missing xs h, missing ys h']
theorem index_first (ys : List (BitVec 8)) (c : BitVec 8) : Vergo.indexByte (c :: ys) c = 0 := by
  simp [Vergo.indexByte, List.findIdx?_cons]
theorem word_fits (x : Int) (h : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) : (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
`

// searchesJoinedText reports whether a model searches for a byte and also puts
// texts together, so that the search may be in such a text.
func searchesJoinedText(model string) bool {
	_, code, _ := strings.Cut(model, "def implementation")
	return strings.Contains(model, "def indexByte") && strings.Contains(code, " ++ ")
}

func ruleProofWith(model, contract, imports, attempts string) string {
	names, lemmas := modelDefinitions(model), ""
	if strings.Contains(model, "def Outcome.bind") {
		names, lemmas = append(names, "bind_done", "bind_panic", "bind_ite"), outcomeLemmas
	}
	if strings.Contains(model, "Outcome.bindOr") {
		names, lemmas = append(names, "bindOr_done", "bindOr_panic", "bindOr_ite"), lemmas+failureLemmas
	}
	if writesNumbers(model) {
		lemmas += numberFacts
	}
	if padsNumbers(model) {
		lemmas += paddedFacts()
	}
	for _, kind := range answerKinds {
		if strings.Contains(model, "(Vergo."+kind+" ") {
			lemmas += "grind_pattern Vergo." + kind + "_range => Vergo." + kind + " key part\n"
		}
	}
	if strings.Contains(model, "(Vergo.answerList ") {
		lemmas += answerListFacts
	}
	if imports != "" && usesTimes(model) {
		names, lemmas = append(names, timeNames(model)...), lemmas+timeFacts(model)
	}
	if ordersFloats(model) {
		names = append(names, floatOrders...)
	}
	switch {
	case calculatesFloats(model):
		// Later steps need to see which operation a number comes from.
		names = append(names, "Vergo.Float64.sub", "Vergo.Float32.sub")
		names = append(names, slices.DeleteFunc(slices.Clone(floatDefinitions), func(name string) bool { return name == "Vergo.Float.rank" || name == "Vergo.Float.isNaN" })...)
	case usesFloats(model):
		names = append(append(names, floatDefinitions...), floatNumbers...)
	}
	if writtenValues.MatchString(model) {
		names = append(names, writtenLookups...)
	}
	if imports != "" && searchesText(model) {
		facts := []string{}
		if strings.Contains(model, "def indexByte") {
			lemmas, facts = lemmas+byteFacts, append(facts, "byte_fact")
			if searchesJoinedText(model) {
				lemmas += joinedFacts
			}
		}
		if strings.Contains(model, "def indexText") {
			lemmas, facts = lemmas+textFacts, append(facts, "text_fact")
		}
		lemmas += "macro \"search_fact\" : tactic => `(tactic| first | " + strings.Join(facts, " | ") + ")\n"
	}
	if strings.Contains(contract, "def ruleHolds") {
		names, lemmas = append(names, "holds_ite", "ruleHolds"), lemmas+holdsLemma
	}
	return strings.NewReplacer("DEFINITIONS", strings.Join(names, ", "), "OUTCOME\n", lemmas,
		"IMPORTS", imports, "ATTEMPTS", "  first\n  | done\n"+attempts).Replace(ruleProof)
}
