package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

type tryReport struct {
	Seed   uint64                `json:"seed"`
	Rules  []try.Result          `json:"rules"`
	Errors []core.DiscoveryIssue `json:"errors,omitempty"`
}

func tryModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("try", flag.ContinueOnError)
	tries := f.Int("n", 10000, "inputs per rule")
	seed := f.Uint64("seed", 42, "generator seed")
	budget := f.Duration("time", 5*time.Second, "search time per rule")
	save := f.Bool("save", false, "save each failure as a Go test")
	run, patterns, err := parseRuleArgs(f, args)
	if err != nil {
		return nil, "", err
	}
	if *tries < 1 || *budget <= 0 {
		return nil, "", moduleError("invalid_arguments", errors.New("-n and -time must be positive"))
	}
	report := tryReport{Seed: *seed, Rules: []try.Result{}}
	found, constants, err := core.FindRules(root, run, patterns...)
	report.Errors = found.Errors
	if text, err := checkRules(found, err); err != nil {
		return report, text, err
	}
	if len(found.Rules) == 0 {
		return report, noRules(run), nil
	}
	report.Rules, err = tryRules(root, found.Rules, constants, try.Options{Tries: *tries, Seed: *seed, Budget: *budget})
	if err != nil {
		return report, "", err
	}
	var out strings.Builder
	pkg := ""
	for i := range report.Rules {
		r := &report.Rules[i]
		if *save && r.Failure != nil && !r.Failure.Hung && !r.Failure.Unrepeatable && !r.Failure.Outside && !r.Failure.Waits {
			if err := r.Save(root); err != nil {
				return report, out.String(), moduleError("save_failed", err)
			}
		}
		if r.Package != pkg {
			pkg = r.Package
			fmt.Fprintln(&out, pkg)
		}
		writeTried(&out, *r)
	}
	counts := map[string]int{}
	for _, r := range report.Rules {
		counts[r.Status]++
	}
	text := strings.TrimRight(out.String(), "\n")
	out.Reset()
	barely := ""
	if n := counts[try.BarelyTested]; n != 0 {
		barely = fmt.Sprintf("%d barely tested, ", n)
	}
	fmt.Fprintf(&out, "%s\n\n%d passed, %s%d broken, %d not tried\n", text, counts[try.Passed], barely, counts[try.Broken], counts[try.Unsupported]+counts[try.Crashed])
	if counts[try.Passed] != 0 {
		fmt.Fprintln(&out, "Passed means no failing input was found, not that none exists.")
	}
	if barely != "" {
		fmt.Fprintln(&out, "Barely tested means the same, but almost every input left the rule at an early return true. Build valid inputs inside the rule, or raise -n.")
	}
	switch {
	case counts[try.Broken] != 0:
		return report, out.String(), moduleError("rule_broken", errors.New("some rules are broken"))
	case counts[try.Passed]+counts[try.BarelyTested] != len(report.Rules):
		return report, out.String(), moduleError("rule_not_tried", errors.New("some rules were not tried"))
	}
	return report, out.String(), nil
}

// tryRules runs every rule.
func tryRules(root string, rules []core.Rule, constants map[string]*core.Constants, opts try.Options) ([]try.Result, error) {
	results := make([]try.Result, 0, len(rules))
	err := tryPackages(root, rules, constants, opts, func(string) {}, func(_ int, group []try.Result) { results = append(results, group...) })
	return results, err
}

// tryPackages runs every rule, one package at a time. Rules are sorted by
// package, and each package is one test binary. It calls before with the name
// of a package, and after with its results and the index of its first rule.
func tryPackages(root string, rules []core.Rule, constants map[string]*core.Constants, opts try.Options, before func(pkg string), after func(first int, group []try.Result)) error {
	for first := 0; first < len(rules); {
		rest := rules[first:]
		n := slices.IndexFunc(rest, func(r core.Rule) bool { return r.Package != rest[0].Package })
		if n < 0 {
			n = len(rest)
		}
		before(rest[0].Package)
		group, err := try.Run(context.Background(), root, rest[:n], constants[rest[0].Tested], opts)
		if err != nil {
			return moduleError("try_failed", err)
		}
		after(first, group)
		first += n
	}
	return nil
}

func zeroedFields(r try.Result) string {
	verb := "was"
	if len(r.Zeroed) > 1 {
		verb = "were"
	}
	return fmt.Sprintf("%s %s always zero, because vergo try cannot make a value of that type.", strings.Join(r.Zeroed, ", "), verb)
}

// triedInputs says how many inputs a rule had, and how many of them it left
// at an early return true.
func triedInputs(r try.Result) string {
	text := fmt.Sprintf("%d inputs", r.Tried)
	if r.Early != 0 {
		text += fmt.Sprintf(", %d ended at an early return true", r.Early)
	}
	return text
}

func writeTried(out *strings.Builder, r try.Result) {
	switch r.Status {
	case try.Passed, try.BarelyTested:
		status := "passed  "
		if r.Status == try.BarelyTested {
			status = "barely tested "
		}
		fmt.Fprintf(out, "  %s %s (%s)\n", status, r.Name, triedInputs(r))
		switch rest := r.Tried - r.Early; {
		case rest == 0:
			fmt.Fprintf(out, "           The rest of the rule was never checked. Most inputs stopped at %s.\n", scanLocation(*r.EarlyAt))
		case rest <= r.Tried/10:
			fmt.Fprintf(out, "           Only %s went further. Most stopped at %s.\n", plural(rest, "input"), scanLocation(*r.EarlyAt))
		}
		if r.Message != "" {
			fmt.Fprintf(out, "           %s\n", r.Message)
		}
		if len(r.Zeroed) != 0 {
			fmt.Fprintf(out, "           %s\n", zeroedFields(r))
		}
	case try.Broken:
		result := r.Failure.Panic
		if result == "" {
			result = "false"
		}
		fmt.Fprintf(out, "  broken   %s\n\n    %s\n    = %s\n\n", r.Name, r.Call(), result)
		for _, in := range r.Failure.Inputs {
			if name := in.Note(); name != "" {
				fmt.Fprintf(out, "    %s is %s\n", in.Name, name)
			}
		}
		if len(r.Zeroed) != 0 {
			fmt.Fprintf(out, "    %s\n", zeroedFields(r))
		}
		fmt.Fprintf(out, "    %s\n", scanLocation(r.Location))
		switch {
		case r.Failure.Unrepeatable:
			fmt.Fprintln(out, "    A second call with this input did not fail, so the rule depends on something besides its inputs.")
		case r.Failure.Hung:
			fmt.Fprintln(out, "    Not saved as a Go test, because the test would not finish either.")
		case r.Failure.Outside:
			fmt.Fprintln(out, "    Not saved as a Go test, because Vergo made up the code behind an interface or function. Write a type that returns these values to repeat it.")
		case r.Failure.Waits:
			fmt.Fprintln(out, "    Not saved as a Go test, because the code waits. Vergo called it with a clock that skips such times.")
		case r.Saved != "":
			fmt.Fprintf(out, "    Saved as a Go test in %s\n", r.Saved)
		default:
			fmt.Fprintf(out, "    Save it as a Go test with vergo try -run '^%s$' -save\n", r.Name)
		}
		fmt.Fprintln(out)
	default:
		fmt.Fprintf(out, "  %-8s %s\n           %s\n", map[string]string{try.Unsupported: "skipped", try.Crashed: "crashed"}[r.Status], r.Name, r.Message)
	}
}
