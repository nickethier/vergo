package main

import (
	"fmt"
	"strings"

	"github.com/nickethier/vergo/pkg/shared/conformance"
)

// A row describes one recorded invocation, or a declared test for which
// there is no current artifact. Never aggregate subtest coverage gates.
type testEvidence struct {
	Test        string             `json:"test"`
	Method      string             `json:"method"`
	Status      string             `json:"status"`
	Spec        string             `json:"spec,omitempty"`
	Module      string             `json:"module,omitempty"`
	Invariant   string             `json:"invariant,omitempty"`
	Monitor     *monitorCounts     `json:"monitor,omitempty"`
	Campaign    *campaignCounts    `json:"campaign,omitempty"`
	Models      []modelAttribution `json:"models,omitempty"`
	NextCommand string             `json:"next_command"`
}

type monitorCounts struct {
	Orders    int  `json:"orders"`
	MaxOrders int  `json:"max_orders"`
	Exhausted bool `json:"exhausted"`
}

type campaignCounts struct {
	Unique    int                         `json:"unique_traces"`
	Generated int                         `json:"generated_traces"`
	Saved     int                         `json:"saved_traces"`
	Coverage  []conformance.CoverageEntry `json:"coverage,omitempty"`
}

type modelAttribution struct {
	Target string `json:"target"`
	Match  string `json:"match"`
	Status string `json:"link_status"`
}

func (p *plannedCheck) testEvidence(root string, localPassed bool) []testEvidence {
	c := p.check
	var rep conformanceReport
	// A stale or incompatible report is historical data. Do not infer a
	// method, campaign or relationship from it or from a Go test name.
	byTest := make(map[string][]conformance.Artifact)
	if c.Freshness == "fresh" && conformance.DecodeGenerated(c.Report, &rep) == nil {
		for _, a := range rep.Artifacts {
			if a.Version != 1 {
				continue
			}
			name, _, _ := strings.Cut(a.Test, "/")
			byTest[name] = append(byTest[name], a)
		}
	}
	next := c.Rerun
	if c.Freshness == "fresh" && c.Status == "linked_target_unverified" {
		var bad []string
		for _, id := range p.target.LinkedTargets() {
			if c.LinkStatuses[id] != "fresh" {
				bad = append(bad, id)
			}
		}
		if len(bad) != 0 {
			next = "vergo verify " + strings.Join(bad, " ")
		}
	}
	var rows []testEvidence
	for _, name := range p.target.Tests {
		if len(byTest[name]) == 0 {
			status := c.Freshness
			if status == "fresh" {
				status = "missing"
			}
			rows = append(rows, testEvidence{Test: name, Method: "unknown", Status: status, NextCommand: next})
		}
		for _, a := range byTest[name] {
			row := testEvidence{
				Test: a.Test, Method: a.Method, Status: a.Status, NextCommand: next,
				Spec: a.Spec, Module: a.Module, Invariant: a.Invariant,
			}
			switch {
			case a.Kind == "trace" && (a.Method == "linearizability" || a.Method == "causal_monitor"):
			// These methods do not enumerate causal orders.
			case a.Kind == "trace" && a.Method == "causal_exhaustive":
				row.Monitor = &monitorCounts{a.Orders, a.MaxOrders, a.Exhausted}
			case a.Kind == "mbt" && a.Method == "mbt":
				row.Campaign = &campaignCounts{a.UniqueTraces, a.GeneratedTraces, a.SavedTraces, a.Coverage}
				// Only manifest selectors are safe for command suggestions.
				if a.Test == name && c.Status != "linked_target_unverified" {
					row.NextCommand = fmt.Sprintf("vergo inspect -target %s -test %s", p.target.Name, name)
				}
			default:
				row.Method = "unknown"
			}
			// A matching generated campaign and fresh linked evidence are
			// separate requirements. Never attribute model coverage to a
			// failed report, even if its spec selectors happen to match.
			for _, m := range p.relations {
				if m.Engine != engineQuint {
					continue
				}
				match := "unrelated"
				if p.matchesModel(root, a, m) {
					match = "unverified"
					if localPassed && c.LinkStatuses[m.Name] == "fresh" {
						match = "matched"
					}
				}
				row.Models = append(row.Models, modelAttribution{m.Name, match, c.LinkStatuses[m.Name]})
			}
			rows = append(rows, row)
		}
	}
	return rows
}

func writeTestEvidence(out *strings.Builder, rows []testEvidence) {
	out.WriteString("\nTest evidence\n")
	inspect := false
	for _, row := range rows {
		inspect = inspect || row.Method == "unknown" || strings.HasPrefix(row.NextCommand, "vergo inspect ")
		fmt.Fprintf(out, "  %s %s (%s)", row.Test, row.Method, row.Status)
		if campaign := row.Campaign; campaign != nil {
			passed := 0
			for _, gate := range campaign.Coverage {
				if gate.Passed {
					passed++
				}
			}
			fmt.Fprintf(out, " %d sequences from the model, %d saved, %d different, %d of %d requirements met", campaign.Generated, campaign.Saved, campaign.Unique, passed, len(campaign.Coverage))
		}
		if m := row.Monitor; m != nil {
			fmt.Fprintf(out, " orders=%d cap=%d exhausted=%t", m.Orders, m.MaxOrders, m.Exhausted)
		}
		for _, m := range row.Models {
			fmt.Fprintf(out, "\n    %s %s (link %s)", m.Target, m.Match, m.Status)
		}
		fmt.Fprintf(out, "\n    %s\n", row.NextCommand)
	}
	if inspect {
		out.WriteString("  For trusted tests calling mbt.Run directly, vergo inspect -target ID -test NAME runs Go setup and cleanup.\n")
	}
}
