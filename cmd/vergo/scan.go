package main

import (
	"cmp"
	"fmt"
	"maps"
	"path/filepath"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

func scanModule(root string, args []string) (any, string, error) {
	const allFlag = "--all-blockers"
	allBlockers := slices.Contains(args, allFlag)
	args = slices.DeleteFunc(slices.Clone(args), func(s string) bool { return s == allFlag })
	for _, pattern := range args {
		if pattern == "" || strings.HasPrefix(pattern, "-") || strings.Contains(pattern, "=") || strings.HasSuffix(pattern, ".go") {
			return nil, "", moduleError("invalid_arguments", fmt.Errorf("expected a Go package pattern, got %q", pattern))
		}
	}
	var report core.DiscoveryReport
	var err error
	if len(args) == 1 && strings.Contains(args[0], ":") && !filepath.IsAbs(args[0]) {
		a := authorOptions{selector: args[0]}
		if e := a.parseSelector(); e != nil {
			return nil, "", moduleError("invalid_arguments", e)
		}
		if allBlockers {
			report, err = core.DiscoverBlockers(root, a.target.Func, a.target.Package)
		} else {
			report, err = core.DiscoverSelector(root, a.target.Package, a.target.Func)
		}
	} else if allBlockers {
		report, err = core.DiscoverBlockers(root, "", args...)
	} else {
		report, err = core.Discover(root, args...)
	}
	var out strings.Builder
	for _, p := range report.Packages {
		fmt.Fprintf(&out, "%s\n", p.Package)
		if p.FailedStage != "" {
			fmt.Fprintln(&out, "    Failed stage", p.FailedStage)
		}
		for _, issue := range p.Errors {
			writeScanIssue(&out, "load_error", issue)
		}
		for _, s := range p.Symbols {
			fmt.Fprintf(&out, "  %s %s (%s)\n", s.Status, s.QualifiedName, scanLocation(s.Location))
			writeSelection(&out, p.Package, s.Selection)
			if s.Blocker != nil {
				fmt.Fprintln(&out, "    Failed stage", s.FailedStage)
				if s.Blocker.Feature != "" {
					fmt.Fprintln(&out, "    Go feature", s.Blocker.Feature)
				}
				writeScanIssue(&out, s.Blocker.Code, *s.Blocker)
				writeBlockers(&out, s.Blockers)
			} else {
				for _, rule := range s.Assumptions() {
					fmt.Fprintf(&out, "    %s\n", rule)
				}
				for _, rule := range s.SkippedFields {
					fmt.Fprintf(&out, "    %s\n", rule)
				}
				fmt.Fprintf(&out, "    %s\n", s.NextAction)
			}
		}
	}
	for _, issue := range report.Errors {
		writeScanIssue(&out, "load_error", issue)
	}
	stats := report.Stats
	fmt.Fprintf(&out, "\n%d packages, %d load errors, %d candidates, %d blocked\n", stats.Packages, stats.LoadErrors, stats.Candidates, stats.Blocked)
	if line := featureSummary(stats.FeatureCounts); line != "" {
		fmt.Fprintf(&out, "Blocked by Go feature: %s\n", line)
	}
	fmt.Fprintf(&out, "%.1f ms elapsed, %d bytes allocated, %d bytes on the heap at completion\n", stats.ElapsedMS, stats.AllocatedBytes, stats.HeapAllocBytes)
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

// featureSummary lists blocker features by count, most frequent first.
func featureSummary(counts map[string]int) string {
	features := slices.Collect(maps.Keys(counts))
	slices.SortFunc(features, func(a, b string) int {
		return cmp.Or(cmp.Compare(counts[b], counts[a]), cmp.Compare(a, b))
	})
	parts := make([]string, len(features))
	for i, f := range features {
		parts[i] = fmt.Sprintf("%s %d", f, counts[f])
	}
	return strings.Join(parts, ", ")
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
	fmt.Fprintln(out, "    All known blockers")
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
