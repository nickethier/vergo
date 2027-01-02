package main

import (
	"cmp"
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"
)

// Keep the declared settings separate from the last run. Explaining a
// missing or failed check succeeds as an inspection, never as verification.
type evidenceExplanation struct {
	Plan         planEntry         `json:"plan"`
	Evidence     verificationCheck `json:"evidence"`
	Passed       bool              `json:"passed"`
	WitnessDiffs []witnessDiff     `json:"model_witness_diffs,omitempty"`
	TestEvidence []testEvidence    `json:"test_evidence,omitempty"`
}

func explainEvidence(root string, plan []plannedCheck, r verificationReport, localPassed bool) (any, string, error) {
	resolved, text := renderPlan(plan)
	c := r.Checks[0]
	result := evidenceExplanation{Plan: resolved.Checks[0], Evidence: c, Passed: c.passes()}
	var out strings.Builder
	fmt.Fprintf(&out, "Declared plan\n%s\n\nRecorded evidence\n%s\n", text, verificationSummary(r, true))
	if c.Freshness == "fresh" && c.Inputs != nil {
		if c.Inputs.QuintVersion != "" {
			fmt.Fprintf(&out, "  Quint %s\n", c.Inputs.QuintVersion)
		}
		if c.Inputs.GointVersion != "" {
			fmt.Fprintf(&out, "  goint %s\n", c.Inputs.GointVersion)
		}
		if c.Engine == engineQuint {
			var model quintReport
			if json.Unmarshal(c.Report, &model) == nil && len(model.BMCObservations) == 0 {
				fmt.Fprintf(&out, "  spec_sha256=%s\n", c.Inputs.SpecSHA256)
				if sim := model.Simulation; sim != nil {
					fmt.Fprintf(&out, "  simulation seed=%q samples=%d max_steps=%d\n", sim.Seed, sim.Samples, sim.MaxSteps)
				}
				for _, o := range model.Observations {
					fmt.Fprintf(&out, "  observation %s reached=%t\n", o.Name, o.Reached)
				}
				if model.BMC != nil {
					fmt.Fprintf(&out, "  BMC %s max_steps=%d\n", model.BMC.Status, model.BMC.MaxSteps)
				}
			}
			if result.Passed && len(model.BMCObservations) > 0 {
				diffs, err := explainWitnesses(root, model.BMCObservations)
				if err != nil {
					return nil, "", fmt.Errorf("read model witnesses: %w", err)
				}
				result.WitnessDiffs = diffs
				for _, d := range diffs {
					fmt.Fprintf(&out, "  Model witness %s, step 0 → %d (no MBT replay)\n", d.Goal, d.Step)
					for _, change := range d.Changes {
						fmt.Fprintf(&out, "    %s: %s → %s\n", change.Path, cmp.Or(change.Want, "∅"), cmp.Or(change.Got, "∅"))
					}
				}
			}
		} else {
			var rep conformanceReport
			if json.Unmarshal(c.Report, &rep) == nil {
				for _, a := range rep.Artifacts {
					if a.Spec != "" {
						fmt.Fprintf(&out, "  %s spec=%q module=%q invariant=%q spec_sha256=%s\n", a.Test, a.Spec, a.Module, a.Invariant, a.SpecSHA256)
					}
					if a.CausalSHA256 != "" {
						fmt.Fprintf(&out, "  causal_sha256=%s\n", a.CausalSHA256)
					}
					for _, name := range slices.Sorted(maps.Keys(a.TraceFiles)) {
						fmt.Fprintf(&out, "  %q sha256=%s", name, a.TraceFiles[name])
						if s, ok := a.Sources[name]; ok {
							fmt.Fprintf(&out, " %s execution_sha256=%s", s.Kind, s.ExecutionSHA256)
							if s.SourceSHA256 != "" {
								fmt.Fprintf(&out, " source_sha256=%s", s.SourceSHA256)
							}
							if s.Seed != "" {
								fmt.Fprintf(&out, " seed=%q", s.Seed)
							}
						}
						out.WriteByte('\n')
					}
				}
			}
		}
	}
	if c.Engine == engineConformance {
		result.TestEvidence = plan[0].testEvidence(root, localPassed)
		writeTestEvidence(&out, result.TestEvidence)
	}
	return result, strings.TrimSpace(out.String()), nil
}
