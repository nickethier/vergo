package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

const noRulesHelp = `No rules found.
A rule is a Go function in a _test.go file that is true for every input:

  func RuleCanRefund(paid, refunded, req uint64) bool {
  	return refunded > paid || !CanRefund(paid, refunded, req) || req <= paid-refunded
  }`

var errInvalidRule = errors.New("functions named RuleXxx in test files must be rules")

// checkRules rejects a search that failed or found a function that is not a
// rule, and describes the problem.
func checkRules(found core.RuleReport, err error) (string, error) {
	var out strings.Builder
	if err != nil {
		for _, issue := range found.Errors {
			writeScanIssue(&out, "load_error", issue)
		}
		return out.String(), moduleError("package_load_error", err)
	}
	for _, rule := range found.Rules {
		if rule.Status == core.RuleInvalid {
			fmt.Fprintf(&out, "%s: %s: %s\n  %s\n", scanLocation(rule.Location), rule.Name, rule.Issue.Message, rule.Issue.NextAction)
		}
	}
	if out.Len() != 0 {
		return out.String(), moduleError("invalid_rule", errInvalidRule)
	}
	return "", nil
}

func noRules(run *regexp.Regexp) string {
	if run != nil {
		return fmt.Sprintf("No rules match -run %s", run)
	}
	return noRulesHelp
}

// parseRuleArgs adds -run to f and accepts flags before or after the package
// patterns, as go test does.
func parseRuleArgs(f *flag.FlagSet, args []string) (run *regexp.Regexp, patterns []string, err error) {
	f.SetOutput(io.Discard)
	f.Func("run", "select rules whose name matches the regular expression", func(s string) (err error) {
		run, err = regexp.Compile(s)
		return err
	})
	for rest := args; ; {
		if err := f.Parse(rest); err != nil {
			return nil, nil, moduleError("invalid_arguments", err)
		}
		if f.NArg() == 0 {
			return run, patterns, nil
		}
		pattern := f.Arg(0)
		if pattern == "" || strings.HasPrefix(pattern, "-") || strings.ContainsAny(pattern, "=:") || strings.HasSuffix(pattern, ".go") {
			return nil, nil, moduleError("invalid_arguments", fmt.Errorf("expected a Go package pattern, got %q", pattern))
		}
		patterns, rest = append(patterns, pattern), f.Args()[1:]
	}
}

func rulesModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("rules", flag.ContinueOnError)
	all := f.Bool("all-blockers", false, "list everything that blocks a rule")
	run, patterns, err := parseRuleArgs(f, args)
	if err != nil {
		return nil, "", err
	}
	find := core.Rules
	if *all {
		find = core.RuleBlockers
	}
	report, err := find(root, run, patterns...)
	var out strings.Builder
	counts := map[string]int{}
	pkg := ""
	for _, rule := range report.Rules {
		if rule.Package != pkg {
			pkg = rule.Package
			fmt.Fprintln(&out, pkg)
		}
		counts[rule.Status]++
		fmt.Fprintf(&out, "  %-8s %s%s\n", rule.Status, rule.Name, rule.Signature)
		if rule.Issue != nil {
			fmt.Fprintf(&out, "           %s: %s\n           %s\n", scanLocation(*rule.Issue.Location), rule.Issue.Message, rule.Issue.NextAction)
		}
		if *all && rule.Status == core.RuleBlocked {
			writeEveryBlocker(&out, "           ", rule.Blockers, rule.Complete)
		}
	}
	for _, issue := range report.Errors {
		writeScanIssue(&out, "load_error", issue)
	}
	if err != nil {
		return report, out.String(), moduleError("package_load_error", err)
	}
	if len(report.Rules) == 0 {
		return report, noRules(run), nil
	}
	fmt.Fprintf(&out, "\n%d ready, %d blocked, %d invalid\n", counts[core.RuleReady], counts[core.RuleBlocked], counts[core.RuleInvalid])
	if n := counts[core.RuleInvalid]; n != 0 {
		return report, out.String(), moduleError("invalid_rule", errInvalidRule)
	}
	return report, out.String(), nil
}

// writeEveryBlocker writes what a search for all blockers of one function found.
func writeEveryBlocker(out *strings.Builder, indent string, blockers []core.Blocker, complete bool) {
	fmt.Fprintf(out, "%sEverything that blocks it:\n", indent)
	for i, b := range blockers {
		where, alone := "", ""
		if b.Location != nil {
			where = scanLocation(*b.Location) + ": "
		}
		if b.Alone {
			alone = " (in this function on its own)"
		}
		fmt.Fprintf(out, "%s%3d. %s%s%s\n", indent, i+1, where, b.Message, alone)
	}
	if !complete {
		fmt.Fprintf(out, "%sThe search did not get past the last one, so there can be more.\n", indent)
	}
}
