package main

import (
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

func scanModule(root string, args []string) (any, string, error) {
	for _, pattern := range args {
		if pattern == "" || strings.HasPrefix(pattern, "-") || strings.Contains(pattern, "=") || strings.HasSuffix(pattern, ".go") {
			return nil, "", moduleError("invalid_arguments", fmt.Errorf("expected a Go package pattern, got %q", pattern))
		}
	}
	report, err := core.Discover(root, args...)
	var out strings.Builder
	for _, p := range report.Packages {
		fmt.Fprintf(&out, "%s\n", p.Package)
		for _, issue := range p.Errors {
			writeScanIssue(&out, "load_error", issue)
		}
		for _, s := range p.Symbols {
			fmt.Fprintf(&out, "  %s %s (%s)\n", s.Status, s.QualifiedName, scanLocation(s.Location))
			if s.Blocker != nil {
				writeScanIssue(&out, s.Blocker.Code, *s.Blocker)
			} else {
				if s.Unwind {
					fmt.Fprintf(&out, "    %s\n", core.UnwindAssumption)
				}
				if s.MapOrder {
					fmt.Fprintf(&out, "    %s\n", core.MapOrderAssumption)
				}
				if s.MemoryTriple {
					fmt.Fprintf(&out, "    %s\n", core.MemoryTripleAssumption)
				}
				if s.MemoryPair {
					fmt.Fprintf(&out, "    %s\n", core.MemoryPairAssumption)
				}
				if s.WritableReceiver {
					fmt.Fprintf(&out, "    %s\n", core.WritableReceiverAssumption)
				}
				if s.ReadOnlyReceiver {
					fmt.Fprintf(&out, "    %s\n", core.ReadOnlyReceiverAssumption)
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
	fmt.Fprintf(&out, "%.1f ms elapsed, %d bytes allocated, %d bytes on the heap at completion\n", stats.ElapsedMS, stats.AllocatedBytes, stats.HeapAllocBytes)
	if err != nil {
		err = moduleError("package_load_error", err)
	}
	return report, out.String(), err
}

func writeScanIssue(out *strings.Builder, label string, issue core.DiscoveryIssue) {
	location := ""
	if issue.Location != nil {
		location = " (" + scanLocation(*issue.Location) + ")"
	}
	fmt.Fprintf(out, "    %s%s: %s\n    %s\n", label, location, issue.Message, issue.NextAction)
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
