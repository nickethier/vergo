package main

import (
	"cmp"
	"errors"
	"fmt"
	"strings"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// quintPlan is the resolved contract used by plan, execution and receipt
// validation. MaxSteps applies to simulation and BMCMaxSteps to the bounded check.
type quintPlan struct {
	Spec            string   `json:"spec"`
	Module          string   `json:"module,omitempty"`
	Invariant       string   `json:"invariant"`
	Mode            string   `json:"mode"`
	Observations    []string `json:"observations,omitempty"`
	Samples         int      `json:"samples,omitempty"`
	MaxSteps        int      `json:"max_steps,omitempty"`
	BMCMaxSteps     int      `json:"bmc_max_steps,omitempty"`
	BMCBackend      string   `json:"bmc_backend,omitempty"`
	BMCObservations []string `json:"bmc_observations,omitempty"`
	Seed            string   `json:"seed,omitempty"`
}

func (p *plannedCheck) quintPlan() quintPlan {
	t := p.target
	q := quintPlan{Spec: t.Spec, Module: t.Module, Invariant: t.Invariant, Mode: cmp.Or(t.Mode, "sim")}
	if q.Mode != "bmc" {
		q.Samples, q.MaxSteps = cmp.Or(t.Samples, defaultSamples), cmp.Or(t.MaxSteps, defaultSimSteps)
		q.Observations, q.Seed = t.Observations, t.Seed
	}
	if q.Mode != "sim" {
		// Both modes accept a shared max_steps. In bmc mode the manifest
		// rejects simultaneous bounds. In both mode the BMC override wins.
		q.BMCMaxSteps = cmp.Or(t.BMCMaxSteps, t.MaxSteps, defaultBMCSteps)
		q.BMCBackend = cmp.Or(t.BMCBackend, quint.BackendGoint)
		q.BMCObservations = t.BMCObservations
	}
	return q
}

type planEntry struct {
	Assumptions     []string   `json:"assumptions,omitempty"`
	RuntimeSettings []string   `json:"runtime_settings,omitempty"`
	Target          string     `json:"target"`
	Engine          string     `json:"engine"`
	Platform        string     `json:"platform"`
	Package         string     `json:"package,omitempty"`
	Func            string     `json:"func,omitempty"`
	Machine         []string   `json:"machine,omitempty"`
	Profile         string     `json:"profile,omitempty"`
	Proof           string     `json:"proof,omitempty"`
	Contract        string     `json:"contract,omitempty"`
	Quint           *quintPlan `json:"quint,omitempty"`
	Tests           []string   `json:"tests,omitempty"`
	Race            *bool      `json:"race,omitempty"`
	RequireQuint    *bool      `json:"require_quint,omitempty"`
	Links           []string   `json:"links,omitempty"`
	Implements      []string   `json:"implements,omitempty"`
	UsesKernel      []string   `json:"uses_kernel,omitempty"`
}

type planReport struct {
	Checks []planEntry `json:"checks"`
}

// A plan is static: it neither executes user tests to discover their MBT
// settings nor assumes those settings equal a linked Quint target's bounds.
func planModule(root string, args []string) (any, string, error) {
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", moduleError("invalid_manifest", errors.New(relativeDiagnostic(root, err.Error())))
	}
	checks, err := verificationPlan(file, args)
	if err != nil {
		return nil, "", err
	}
	report, text := renderPlan(checks)
	return report, text, nil
}

func renderPlan(checks []plannedCheck) (planReport, string) {
	var result planReport
	var out strings.Builder
	for _, p := range checks {
		t := p.target
		entry := planEntry{Target: t.Name, Engine: t.Engine, Platform: p.check.Platform, Package: t.Package}
		fmt.Fprintf(&out, "%s [%s] %s", t.Name, entry.Platform, t.Engine)
		switch t.Engine {
		case engineQuint:
			q := p.quintPlan()
			entry.Quint = &q
			entry.Assumptions = []string{"Safety applies to the Quint model under its declared initial states and transitions. Go behavior and liveness remain outside this check."}
			if q.Samples > 0 {
				entry.Assumptions = append(entry.Assumptions, "Simulation samples executions. Each configured observation must be reached independently.")
			}
			if q.BMCMaxSteps > 0 {
				engine := "goint visits every state and"
				if q.BMCBackend == quint.BackendApalache {
					engine = "Apalache"
				}
				entry.Assumptions = append(entry.Assumptions, engine+" checks the invariant only through the configured depth.")
			}
			fmt.Fprintf(&out, " %s module=%s invariant=%s mode=%s", q.Spec, cmp.Or(q.Module, "<default>"), q.Invariant, q.Mode)
			if q.Samples > 0 {
				fmt.Fprintf(&out, " samples=%d max_steps=%d seed=%s observations=%v", q.Samples, q.MaxSteps, cmp.Or(q.Seed, "<random>"), q.Observations)
			}
			if q.BMCMaxSteps > 0 {
				fmt.Fprintf(&out, " bmc_max_steps=%d bmc_backend=%s", q.BMCMaxSteps, q.BMCBackend)
				if len(q.BMCObservations) > 0 {
					fmt.Fprintf(&out, " bmc_observations=%v", q.BMCObservations)
					entry.Assumptions = append(entry.Assumptions, "Each BMC observation requires an independent reachability witness within the same safety bound.")
				}
			}
		case engineConformance:
			entry.Assumptions = []string{
				"The driver, observation projection and event instrumentation are trusted. Saved executions may be unreachable in the current model.",
				"Coverage counts the source selected by each gate. Exhaustive monitoring requires all orders of the declared log within its limits.",
			}
			entry.RuntimeSettings = []string{"spec_sha256", "observe", "max_samples", "max_steps", "seed", "saved_sources", "coverage", "method", "max_orders", "causal_limits", "witness"}
			race, required := t.RaceEnabled(), t.QuintRequired()
			entry.Tests, entry.Race, entry.RequireQuint = t.Tests, &race, &required
			entry.Links, entry.Implements, entry.UsesKernel = t.Links, t.Implements, t.UsesKernel
			if len(t.UsesKernel) > 0 {
				entry.Assumptions = append(entry.Assumptions, "Kernel links check package dependencies. Actual calls remain trusted.")
			}
			if len(t.Implements) > 0 {
				entry.Assumptions = append(entry.Assumptions, "A generated campaign must match the linked model, module and invariant. Its bounds come from the Go test.")
			}
			fmt.Fprintf(&out, " %s tests=%v race=%t require_quint=%t", t.Package, t.Tests, race, required)
			if len(t.Links) > 0 {
				fmt.Fprintf(&out, " links=%v", t.Links)
			}
			if len(t.Implements) > 0 {
				fmt.Fprintf(&out, " implements=%v", t.Implements)
			}
			if len(t.UsesKernel) > 0 {
				fmt.Fprintf(&out, " uses_kernel=%v (package dependency only)", t.UsesKernel)
			}
		default:
			entry.Func, entry.Machine, entry.Profile, entry.Proof, entry.Contract = t.Func, t.Machine, t.Profile, t.Proof, t.Contract
			fmt.Fprintf(&out, " %s %s profile=%s proof=%s", t.Package, cmp.Or(t.Func, strings.Join(t.Machine, ",")), t.Profile, t.Proof)
		}
		if len(entry.RuntimeSettings) > 0 {
			fmt.Fprintf(&out, "\n  From test artifacts when applicable: %s", strings.Join(entry.RuntimeSettings, ", "))
		}
		for _, assumption := range entry.Assumptions {
			fmt.Fprintf(&out, "\n  %s", assumption)
		}
		result.Checks = append(result.Checks, entry)
		out.WriteByte('\n')
	}
	return result, strings.TrimSuffix(out.String(), "\n")
}
