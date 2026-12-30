package main

import (
	"cmp"
	"fmt"
	"maps"
	"os"
	"path"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// maxSuggestions keeps the start of a scan to about one screen.
const maxSuggestions = 3

func scanModule(root string, args []string) (any, string, error) {
	if os.Getenv("GOGC") == "" {
		// The syntax of a module and all that it imports stays in memory, so the
		// usual limit of twice that is a lot.
		defer debug.SetGCPercent(debug.SetGCPercent(50))
	}
	flags := map[string]bool{"--all": false, "--all-blockers": false, "--generated": false, "--json": false}
	args = slices.DeleteFunc(slices.Clone(args), func(s string) bool {
		_, ok := flags[s]
		if ok {
			flags[s] = true
		}
		return ok
	})
	allBlockers := flags["--all-blockers"]
	for _, pattern := range args {
		if pattern == "" || strings.HasPrefix(pattern, "-") || strings.Contains(pattern, "=") || strings.HasSuffix(pattern, ".go") {
			return nil, "", moduleError("invalid_arguments", fmt.Errorf("expected a Go package pattern, got %q", pattern))
		}
	}
	var report core.DiscoveryReport
	var err error
	one := len(args) == 1 && strings.Contains(args[0], ":") && !filepath.IsAbs(args[0])
	if one {
		a := authorOptions{selector: args[0]}
		if e := a.parseSelector(); e != nil {
			return nil, "", moduleError("invalid_arguments", e)
		}
		if allBlockers {
			report, err = core.DiscoverBlockers(root, a.target.Func, a.target.Package)
		} else {
			report, err = core.DiscoverSelector(root, a.target.Package, a.target.Func)
		}
	} else {
		report, err = core.DiscoverWith(root, core.DiscoverOptions{Blockers: allBlockers, Generated: flags["--generated"]}, args...)
	}
	var out strings.Builder
	// Suggestions need a second load of the packages, and the JSON report does
	// not include them.
	if !flags["--json"] {
		writeScan(&out, root, report, one, one || allBlockers || flags["--all"], allBlockers)
	}
	if err != nil {
		if len(report.Packages) == 1 && report.Packages[0].FailedStage == "declaration" {
			issue := report.Packages[0].Errors[0]
			err = moduleError(issue.Code, fmt.Errorf("%s", issue.Message))
		} else {
			err = moduleError("package_load_error", err)
		}
	}
	return report, out.String(), err
}

func writeScan(out *strings.Builder, root string, report core.DiscoveryReport, one, all, listed bool) {
	stats := report.Stats
	suggested, err := core.Suggest(root, report, maxSuggestions)
	if !one {
		writeSuggestions(out, suggested, stats)
	}
	if all {
		writeSymbols(out, report, one)
		if !one {
			fmt.Fprintln(out)
		}
	} else {
		for _, p := range report.Packages {
			for _, issue := range p.Errors {
				writeScanIssue(out, "load_error", issue)
			}
		}
	}
	for _, issue := range report.Errors {
		writeScanIssue(out, "load_error", issue)
	}
	if one {
		writeNextStep(out, report, suggested)
	}
	if err != nil {
		fmt.Fprintf(out, "No rules suggested: %v\n", err)
	}
	for _, name := range suggested.Unloaded {
		fmt.Fprintf(out, "No rules suggested for %s, because its tests do not load. Check them with go vet %s.\n", name, name)
	}
	if one {
		return
	}
	generated := stats.GeneratedCandidates + stats.GeneratedBlocked // with --generated
	if stats.Candidates+stats.Blocked+generated+stats.GeneratedSkipped == 0 && stats.LoadErrors != 0 {
		return
	}
	fmt.Fprintf(out, "Vergo can model %d of %s in %s.", stats.Candidates, plural(stats.Candidates+stats.Blocked, "function"), plural(stats.Packages, "package"))
	if stats.LoadErrors != 0 {
		fmt.Fprintf(out, " %s.", plural(stats.LoadErrors, "load error"))
	}
	fmt.Fprintln(out)
	if stats.Blocked != 0 {
		fmt.Fprintf(out, "What stops the others: %s.\n", blockerSummary(stats.FeatureCounts))
		fmt.Fprintln(out, "Moving a decision into a small function of numbers, strings, booleans or plain structs often gets past this.")
	}
	if stats.Blocked != 0 && listed {
		fmt.Fprintln(out, "The lists of blockers are estimates. For a list from the compiler, name one function: vergo scan ./pkg:Func --all-blockers.")
	}
	if stats.GeneratedSkipped != 0 {
		fmt.Fprintf(out, "Not checked: %s in generated files. Add --generated to check them too.\n", plural(stats.GeneratedSkipped, "function"))
	}
	if generated != 0 {
		fmt.Fprintf(out, "Not counted: %s in generated files. Vergo can model %d of them.\n", plural(generated, "function"), stats.GeneratedCandidates)
	}
	if all {
		if stats.Candidates != 0 {
			fmt.Fprintln(out, "To state a property in Lean instead of Go, run vergo add ./pkg:Func --name ID.")
		}
		fmt.Fprintf(out, "%.1f ms elapsed, %d bytes allocated, %d bytes on the heap at completion\n", stats.ElapsedMS, stats.AllocatedBytes, stats.HeapAllocBytes)
	} else if stats.Candidates+stats.Blocked != 0 {
		fmt.Fprintln(out, "Run vergo scan --all to see every function, or vergo scan ./pkg:Func to see one.")
	}
}

func writeSuggestions(out *strings.Builder, s core.Suggestions, stats core.DiscoveryStats) {
	if len(s.Rules)+len(s.Tried) != 0 {
		fmt.Fprintf(out, "Start with %s. Each rule below is a guess at what your code should do.\n\n", plural(len(s.Rules)+len(s.Tried), "function"))
		dirs := map[string]bool{}
		for i, r := range slices.Concat(s.Rules, s.Tried) {
			if i == len(s.Rules) {
				fmt.Fprint(out, triedOnly(len(s.Tried), i != 0), "\n\n")
			}
			fmt.Fprintf(out, "%d. %s (%s:%d)\n\n%s\n", i+1, r.Selector, r.Location.File, r.Location.Line, indentRule(r))
			dirs[path.Dir(r.Location.File)] = true
		}
		target := "./..."
		if len(dirs) == 1 {
			for dir := range dirs {
				target = "./" + dir
			}
			if target == "./." {
				target = "."
			}
		}
		fmt.Fprint(out, "Next, put a rule in a _test.go file next to the function and change it to say what you mean. Then run:\n")
		writeCommands(out, target, len(s.Rules) != 0)
		fmt.Fprintln(out)
	}
	if len(s.Others) != 0 {
		names := make([]string, len(s.Others))
		for i, r := range s.Others {
			names[i] = fmt.Sprintf("%s (%s:%d)", r.Selector, r.Location.File, r.Location.Line)
		}
		lead := "You can also write rules about"
		if len(s.Rules)+len(s.Tried) == 0 {
			lead = "You can write rules about"
		}
		fmt.Fprintf(out, "%s %s.\n\n", lead, strings.Join(names, ", "))
	}
	switch {
	case len(s.Rules)+len(s.Tried)+len(s.Others) != 0:
	case s.Covered != 0:
		fmt.Fprintf(out, "Nothing new to suggest. Your rules already call %s that Vergo can model.\n\n", plural(s.Covered, "function"))
	case stats.Candidates+stats.Blocked != 0:
		fmt.Fprint(out, "No rule to suggest here. If you know what must be true of a function, write a rule about it. vergo try can often test it even if Vergo cannot model the function.\n\n")
	}
}

// triedOnly introduces rules about functions that Vergo cannot model.
func triedOnly(n int, more bool) string {
	which, them := "these functions", "them"
	if n == 1 {
		which, them = "this function", "it"
		if more {
			which = "the next function"
		}
	} else if more {
		which = "the next functions"
	}
	return "Vergo cannot model " + which + " yet, so it cannot prove a rule about " + them + ". vergo try can still look for an input that breaks one."
}

// writeCommands says how to go on with a new rule. Only the second command
// needs an installation, and only a function with a model has it.
func writeCommands(out *strings.Builder, target string, provable bool) {
	fmt.Fprintf(out, "  vergo try %s      looks for an input that breaks it. There is nothing else to install.\n", target)
	if provable {
		fmt.Fprintf(out, "  vergo verify %s   tries to prove it for every input. Needs Lean, which vergo setup installs.\n", target)
	}
}

// writeNextStep ends the scan of one function with what to do about it.
func writeNextStep(out *strings.Builder, report core.DiscoveryReport, s core.Suggestions) {
	for i, r := range slices.Concat(s.Rules, s.Tried) {
		if i == len(s.Rules) {
			fmt.Fprintf(out, "\n%s\n", triedOnly(1, false))
		}
		fmt.Fprintf(out, "\nA first rule to try. It is a guess at what the function should do.\n\n%s\n", indentRule(r))
		target := "./" + path.Dir(r.Location.File)
		if target == "./." {
			target = "."
		}
		fmt.Fprint(out, "Put it in a _test.go file next to the function and change it to say what you mean. Then run:\n")
		writeCommands(out, target, i < len(s.Rules))
		return
	}
	switch {
	case len(s.Others) != 0:
		fmt.Fprintln(out, "\nA Go rule can call this function. Run vergo rules --help to see the form of a rule, and vergo try to look for an input that breaks it.")
		return
	case s.Covered+s.CoveredBlocked != 0:
		fmt.Fprintln(out, "\nA Go rule already calls this function. Run vergo rules to see it, and vergo try to look for an input that breaks it.")
		return
	}
	for _, p := range report.Packages {
		for _, symbol := range p.Symbols {
			if symbol.Blocker == nil {
				fmt.Fprintf(out, "\nNo Go rule to suggest for this function. You can state a property in Lean instead.\n%s\n", symbol.NextAction)
			}
		}
	}
}

func indentRule(r core.SuggestedRule) string {
	source := r.Source
	for i, name := range slices.Backward(r.Imports) {
		gap := ""
		if i == len(r.Imports)-1 {
			gap = "\n"
		}
		source = fmt.Sprintf("import %q\n%s%s", name, gap, source)
	}
	source = strings.ReplaceAll(strings.TrimSpace(source), "\t", "    ")
	return strings.ReplaceAll("   "+strings.ReplaceAll(source, "\n", "\n   ")+"\n", "\n   \n", "\n\n")
}

// writeSymbols lists the functions. It leaves out those in generated files
// unless the scan checked them.
func writeSymbols(out *strings.Builder, report core.DiscoveryReport, one bool) {
	for _, p := range report.Packages {
		fmt.Fprintf(out, "%s\n", p.Package)
		if p.FailedStage != "" {
			fmt.Fprintln(out, "    Failed stage", p.FailedStage)
		}
		for _, issue := range p.Errors {
			writeScanIssue(out, "load_error", issue)
		}
		for _, s := range p.Symbols {
			if s.Status == "skipped" {
				continue
			}
			fmt.Fprintf(out, "  %s %s (%s)\n", s.Status, s.QualifiedName, scanLocation(s.Location))
			writeSelection(out, p.Package, s.Selection)
			if s.Blocker != nil {
				fmt.Fprintln(out, "    Failed stage", s.FailedStage)
				if s.Blocker.Feature != "" {
					fmt.Fprintln(out, "    Go feature", s.Blocker.Feature)
				}
				writeScanIssue(out, s.Blocker.Code, *s.Blocker)
				if one {
					if len(s.Blockers) != 0 {
						writeEveryBlocker(out, "    ", s.Blockers, s.Complete)
					}
				} else {
					writeBlockers(out, s.Blockers)
				}
			} else {
				if s.RuleLimit != "" {
					fmt.Fprintf(out, "    %s\n", s.RuleLimit)
				}
				for _, rule := range s.Assumptions() {
					fmt.Fprintf(out, "    %s\n", rule)
				}
				if s.UnknownCalls != "" {
					fmt.Fprintf(out, "    %s\n", s.UnknownCalls)
				}
				for _, rule := range s.SkippedFields {
					fmt.Fprintf(out, "    %s\n", rule)
				}
			}
		}
	}
}

// blockerSummary names the Go features that block the most functions.
func blockerSummary(counts map[string]int) string {
	const shown = 5
	features := slices.Collect(maps.Keys(counts))
	slices.SortFunc(features, func(a, b string) int {
		return cmp.Or(cmp.Compare(counts[b], counts[a]), cmp.Compare(a, b))
	})
	var parts []string
	rest := 0
	for _, f := range features {
		info, ok := core.LookupFeature(core.Feature(f))
		if len(parts) == shown || !ok {
			rest += counts[f]
			continue
		}
		title := info.Title
		if info.ID == core.FeatureMethod {
			title = "unsupported forms of method" // many methods are supported
		}
		parts = append(parts, fmt.Sprintf("%s (%d)", title, counts[f]))
	}
	if rest != 0 {
		parts = append(parts, fmt.Sprintf("other reasons (%d)", rest))
	}
	return strings.Join(parts, "; ")
}

func writeScanIssue(out *strings.Builder, label string, issue core.DiscoveryIssue) {
	location := ""
	if issue.Location != nil {
		location = " (" + scanLocation(*issue.Location) + ")"
	}
	fmt.Fprintf(out, "    %s%s: %s\n    %s\n", label, location, issue.Message, issue.NextAction)
}

func writeBlockers(out *strings.Builder, blockers []core.Blocker) {
	if len(blockers) == 0 {
		return
	}
	fmt.Fprintln(out, "    All known blockers, estimated")
	for _, b := range blockers {
		fmt.Fprintf(out, "      %s: %s", b.Fix, b.Message)
		if b.Location != nil {
			fmt.Fprintf(out, " (%s)", scanLocation(*b.Location))
		}
		if b.Via != "" {
			fmt.Fprintf(out, " via %s", b.Via)
		}
		fmt.Fprintln(out)
	}
}

func scanLocation(loc core.Location) string {
	if loc.Column != 0 {
		return fmt.Sprintf("%s:%d:%d", loc.File, loc.Line, loc.Column)
	}
	if loc.Line != 0 {
		return fmt.Sprintf("%s:%d", loc.File, loc.Line)
	}
	return loc.File
}

func writeSelection(out *strings.Builder, pkg string, s core.Selection) {
	if s.Provenance == "" {
		return
	}
	if s.ConcreteSelector != "" {
		fmt.Fprintf(out, "    %s:%s (%s)\n", pkg, s.ConcreteSelector, s.Provenance)
	} else {
		fmt.Fprintln(out, "    Requires explicit type arguments")
	}
	for _, origin := range []string{s.InlinedLoop, s.InlinedStorage} {
		if origin != "" {
			fmt.Fprintln(out, "    Inlined", origin)
		}
	}
}
