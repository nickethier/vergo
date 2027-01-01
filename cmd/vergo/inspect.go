package main

import (
	"cmp"
	"errors"
	"flag"
	"fmt"
	"io"
	"path/filepath"
	"reflect"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/conformance"
)

const inspectionScope = "Diagnostic only. The selected mbt.Run stops at configuration. Other test code runs. No receipt. Paths are relative to the Go module."

type inspectionReport struct {
	Target       string                   `json:"target"`
	Package      string                   `json:"package"`
	Test         string                   `json:"test"`
	Race         bool                     `json:"race"`
	RequireQuint bool                     `json:"require_quint"`
	SavedOnly    bool                     `json:"saved_only"`
	SpecSHA256   string                   `json:"spec_sha256,omitempty"`
	Campaign     conformance.CampaignPlan `json:"campaign"`
	Models       []inspectionModel        `json:"models"`
	Scope        string                   `json:"scope"`
}

type inspectionModel struct {
	Target                string    `json:"target"`
	Relation              string    `json:"relation"`
	Plan                  quintPlan `json:"plan"`
	ModelDifferences      []string  `json:"model_differences"`
	SimulationDifferences []string  `json:"simulation_differences"`
}

func inspectMBTModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("inspect", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	target := f.String("target", "", "go-conformance target")
	test := f.String("test", "", "MBT test")
	if f.Parse(args) != nil || f.NArg() != 0 || *target == "" || *test == "" {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["inspect"]))
	}
	path := filepath.Join(root, manifest.Filename)
	before, err := hashRegularFile(path)
	if err != nil {
		return nil, "", err
	}
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", err
	}
	cfg, name, err := selectMBTTest(file, *target, *test, "")
	if err != nil {
		return nil, "", err
	}
	checks, err := verificationPlan(file, []string{cfg.Name})
	if err != nil {
		return nil, "", err
	}
	p := &checks[0]
	// Prefer current recorded method evidence to executing a monitor as an MBT driver.
	receipts, readErr := openReceipts(root, false)
	if readErr == nil && receipts != nil {
		p.readStatus(root, receipts)
		receipts.Close()
		if err := monitorInspectionError(p.testEvidence(root, false), cfg.Name, name); err != nil {
			return nil, "", err
		}
	}
	inputs, _, _, err := p.collectGoInputs(root, nil, nil)
	if err != nil {
		return nil, "", err
	}
	r, err := runMBTDriver(root, cfg, conformance.ReplayRequest{Inspect: true, Campaign: true, Test: name})
	if err != nil {
		return nil, "", err
	}
	if after, err := hashRegularFile(path); err != nil || before != after {
		return nil, "", errors.New("manifest changed during inspection")
	}
	current, _, _, err := p.collectGoInputs(root, nil, nil)
	if err != nil {
		return nil, "", err
	}
	if !reflect.DeepEqual(inputs, current) {
		return nil, "", errors.New("Go test inputs changed during inspection")
	}
	campaign, err := inspectedCampaign(root, p.testDir, r)
	if err != nil {
		return nil, "", err
	}
	out := inspectionReport{
		Target: cfg.Name, Package: cfg.Package, Test: name,
		Race: cfg.RaceEnabled(), RequireQuint: cfg.QuintRequired(),
		SavedOnly: campaign.Traces == 0, SpecSHA256: r.SpecSHA256,
		Campaign: campaign, Scope: inspectionScope, Models: []inspectionModel{},
	}
	for _, linked := range file.Targets {
		if linked.Engine != engineQuint || !slices.Contains(cfg.LinkedTargets(), linked.Name) {
			continue
		}
		relation := "links"
		if slices.Contains(cfg.Implements, linked.Name) {
			relation = "implements"
		}
		out.Models = append(out.Models, compareCampaign(campaign, linked, relation))
	}
	return out, out.text(), nil
}

func monitorInspectionError(rows []testEvidence, target, name string) error {
	var method string
	for _, row := range rows {
		if row.Test != name {
			continue
		}
		if row.Method != "causal_exhaustive" && row.Method != "causal_monitor" {
			return nil
		}
		method = row.Method
	}
	if method == "" {
		return nil
	}
	return fmt.Errorf("%s uses %s and has no mbt.Run campaign settings. Use vergo explain %s for recorded evidence or vergo verify %s to rerun", name, method, target, target)
}

func inspectedCampaign(root, dir string, r conformance.ReplayResult) (conformance.CampaignPlan, error) {
	var empty conformance.CampaignPlan
	if r.Status != "inspected" || r.Campaign == nil {
		return empty, errors.New("missing campaign settings, update the test's Vergo dependency and call mbt.Run directly")
	}
	c := *r.Campaign
	if c.Gates == nil || c.Observe == nil || r.Timeline != nil || r.ReplayCommand != "" ||
		r.Executed != 0 || r.Steps != 0 || r.Diagnosis != "" || r.Artifact != "" || r.Annotated || r.Attempts != 0 || r.ReducedSteps != 0 || len(r.Reduced) != 0 ||
		r.Module != c.Module || r.Invariant != c.Invariant || !slices.Equal(r.Observe, c.Observe) || r.RegressionsDir != c.RegressionsDir || r.TracesDir != c.TracesDir ||
		(c.Spec == "") != (r.SpecSHA256 == "") || c.Traces < 0 ||
		(c.Traces > 0 && (c.Spec == "" || c.MaxSamples < c.Traces || c.MaxSteps < 1)) ||
		(c.Traces == 0 && (c.MaxSamples != 0 || c.MaxSteps != 0 || c.Seed != "" || (c.RegressionsDir == "" && c.TracesDir == ""))) {
		return empty, errors.New("inconsistent MBT inspection result")
	}
	// A newer or incompatible test library must not silently change gate
	// semantics. Plan emits unique names in lexical order.
	for i, g := range c.Gates {
		if g.Name == "" || g.MinTraces < 1 || i > 0 && c.Gates[i-1].Name >= g.Name ||
			!slices.Contains([]string{"generated", "saved", "unique", "all"}, g.Scope) ||
			g.Scope == "generated" && c.Traces == 0 || g.Scope == "saved" && c.TracesDir == "" && c.RegressionsDir == "" {
			return empty, fmt.Errorf("invalid inspection gate %q", g.Name)
		}
	}
	p := plannedCheck{testDir: dir}
	for _, path := range []*string{&c.Spec, &c.RegressionsDir, &c.TracesDir} {
		if *path != "" {
			rel, err := p.moduleRelativeSpec(root, *path)
			if err != nil {
				return empty, fmt.Errorf("campaign path %q: %w", *path, err)
			}
			*path = rel
		}
	}
	if c.Spec != "" {
		sum, _, err := specClosureFiles(root, c.Spec)
		if err != nil {
			return empty, err
		}
		if sum != r.SpecSHA256 {
			return empty, errors.New("campaign specification changed during inspection")
		}
	}
	return c, nil
}

// Only the selected test is compared. A different test on this target may
// implement the model. Simulation settings are independent of MBT bounds.
func compareCampaign(c conformance.CampaignPlan, t manifest.Target, relation string) inspectionModel {
	p := plannedCheck{target: t}
	q := p.quintPlan()
	m := inspectionModel{Target: t.Name, Relation: relation, Plan: q, ModelDifferences: []string{}, SimulationDifferences: []string{}}
	if c.Traces == 0 {
		m.ModelDifferences = append(m.ModelDifferences, "saved_only")
	}
	if c.Spec != q.Spec {
		m.ModelDifferences = append(m.ModelDifferences, "spec")
	}
	if c.Module != q.Module {
		m.ModelDifferences = append(m.ModelDifferences, "module")
	}
	if c.Invariant != q.Invariant {
		m.ModelDifferences = append(m.ModelDifferences, "invariant")
	}
	if c.Traces > 0 && q.Samples > 0 {
		if c.MaxSamples != q.Samples {
			m.SimulationDifferences = append(m.SimulationDifferences, "max_samples")
		}
		if c.MaxSteps != q.MaxSteps {
			m.SimulationDifferences = append(m.SimulationDifferences, "max_steps")
		}
		if c.Seed != q.Seed {
			m.SimulationDifferences = append(m.SimulationDifferences, "seed")
		}
	}
	return m
}

func (r inspectionReport) text() string {
	var b strings.Builder
	c := r.Campaign
	fmt.Fprintf(&b, "%s %s (%s) race=%t require_quint=%t\n%s", r.Target, r.Test, r.Package, r.Race, r.RequireQuint, r.Scope)
	fmt.Fprintf(&b, "\n  spec=%s module=%s invariant=%s", cmp.Or(c.Spec, "<none>"), cmp.Or(c.Module, "<default>"), cmp.Or(c.Invariant, "<none>"))
	if r.SavedOnly {
		b.WriteString("\n  saved only")
	} else {
		fmt.Fprintf(&b, "\n  traces=%d max_samples=%d max_steps=%d seed=%s", c.Traces, c.MaxSamples, c.MaxSteps, cmp.Or(c.Seed, "<random>"))
	}
	fmt.Fprintf(&b, " synctest=%t allow_zero_steps=%t observe=%s", c.Synctest, c.AllowZeroSteps, cmp.Or(strings.Join(c.Observe, ","), "<all>"))
	fmt.Fprintf(&b, "\n  regressions_dir=%s traces_dir=%s", cmp.Or(c.RegressionsDir, "<none>"), cmp.Or(c.TracesDir, "<none>"))
	for _, g := range c.Gates {
		fmt.Fprintf(&b, "\n  require %q scope=%s min_traces=%d", g.Name, g.Scope, g.MinTraces)
	}
	for _, m := range r.Models {
		q := m.Plan
		fmt.Fprintf(&b, "\n%s %s (%s) spec=%s module=%s invariant=%s", m.Relation, m.Target, q.Mode, q.Spec, cmp.Or(q.Module, "<default>"), q.Invariant)
		if q.Samples > 0 {
			fmt.Fprintf(&b, " samples=%d max_steps=%d seed=%s", q.Samples, q.MaxSteps, cmp.Or(q.Seed, "<random>"))
		}
		if q.BMCMaxSteps > 0 {
			fmt.Fprintf(&b, " bmc_max_steps=%d bmc_backend=%s", q.BMCMaxSteps, q.BMCBackend)
		}
		fmt.Fprintf(&b, "\n  model differences=%v", m.ModelDifferences)
		if len(m.SimulationDifferences) > 0 {
			fmt.Fprintf(&b, " independent simulation differences=%v", m.SimulationDifferences)
		}
	}
	return b.String()
}
