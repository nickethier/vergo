package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"math/big"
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
	var out strings.Builder
	if err != nil {
		for _, issue := range found.Errors {
			writeScanIssue(&out, "load_error", issue)
		}
		return report, out.String(), moduleError("package_load_error", err)
	}
	if len(found.Rules) == 0 {
		return report, noRules(run), nil
	}
	for _, rule := range found.Rules {
		if rule.Status == core.RuleInvalid {
			fmt.Fprintf(&out, "%s: %s: %s\n  %s\n", scanLocation(rule.Location), rule.Name, rule.Issue.Message, rule.Issue.NextAction)
		}
	}
	if out.Len() != 0 {
		return report, out.String(), moduleError("invalid_rule", errInvalidRule)
	}
	// Rules are sorted by package, and each package is one test binary.
	for rest := found.Rules; len(rest) != 0; {
		n := slices.IndexFunc(rest, func(r core.Rule) bool { return r.Package != rest[0].Package })
		if n < 0 {
			n = len(rest)
		}
		group := rest[:n]
		rest = rest[n:]
		results, err := try.Run(context.Background(), root, group, constants[group[0].Tested], try.Options{Tries: *tries, Seed: *seed, Budget: *budget})
		if err != nil {
			return report, out.String(), moduleError("try_failed", err)
		}
		fmt.Fprintln(&out, group[0].Package)
		for _, r := range results {
			if *save && r.Failure != nil && !r.Failure.Hung && !r.Failure.Unrepeatable {
				if err := r.Save(root); err != nil {
					return report, out.String(), moduleError("save_failed", err)
				}
			}
			report.Rules = append(report.Rules, r)
			writeTried(&out, r)
		}
	}
	counts := map[string]int{}
	for _, r := range report.Rules {
		counts[r.Status]++
	}
	text := strings.TrimRight(out.String(), "\n")
	out.Reset()
	fmt.Fprintf(&out, "%s\n\n%d passed, %d broken, %d not tried\n", text, counts[try.Passed], counts[try.Broken], counts[try.Unsupported]+counts[try.Crashed])
	if counts[try.Passed] != 0 {
		fmt.Fprintln(&out, "Passed means no failing input was found, not that none exists.")
	}
	switch {
	case counts[try.Broken] != 0:
		return report, out.String(), moduleError("rule_broken", errors.New("some rules are broken"))
	case counts[try.Passed] != len(report.Rules):
		return report, out.String(), moduleError("rule_not_tried", errors.New("some rules were not tried"))
	}
	return report, out.String(), nil
}

func writeTried(out *strings.Builder, r try.Result) {
	switch r.Status {
	case try.Passed:
		fmt.Fprintf(out, "  passed   %s (%d inputs)\n", r.Name, r.Tried)
	case try.Broken:
		result := r.Failure.Panic
		if result == "" {
			result = "false"
		}
		fmt.Fprintf(out, "  broken   %s\n\n    %s\n    = %s\n\n", r.Name, r.Call(), result)
		for _, in := range r.Failure.Inputs {
			if name := extremeValue(in.Value); name != "" {
				fmt.Fprintf(out, "    %s is %s\n", in.Name, name)
			}
		}
		fmt.Fprintf(out, "    %s\n", scanLocation(r.Location))
		switch {
		case r.Failure.Unrepeatable:
			fmt.Fprintln(out, "    A second call with this input did not fail, so the rule depends on something besides its inputs.")
		case r.Failure.Hung:
			fmt.Fprintln(out, "    Not saved as a Go test, because the test would not finish either.")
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

// extremeValue describes the integers next to a type limit, which people
// rarely recognize on sight.
func extremeValue(s string) string {
	x, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return ""
	}
	for _, bits := range []uint{64, 32} {
		one := big.NewInt(1)
		for _, limit := range []struct {
			name  string
			value *big.Int
		}{
			{fmt.Sprintf("the largest uint%d", bits), new(big.Int).Sub(new(big.Int).Lsh(one, bits), one)},
			{fmt.Sprintf("the largest int%d", bits), new(big.Int).Sub(new(big.Int).Lsh(one, bits-1), one)},
			{fmt.Sprintf("the smallest int%d", bits), new(big.Int).Neg(new(big.Int).Lsh(one, bits-1))},
		} {
			distance := new(big.Int).Sub(x, limit.value)
			switch {
			case distance.Sign() == 0:
				return limit.name
			case new(big.Int).Abs(distance).Cmp(big.NewInt(1000)) > 0:
			case distance.Sign() < 0:
				return fmt.Sprintf("%s minus %d", limit.name, new(big.Int).Neg(distance))
			default:
				return fmt.Sprintf("%s plus %d", limit.name, distance)
			}
		}
	}
	return ""
}
