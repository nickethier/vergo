package main

import (
	"bytes"
	"context"
	"encoding/hex"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

type replayReport struct {
	HeapFirst  *conform.HeapRecord `json:"heap_first,omitempty"`
	witness    *regressionWitness
	Shrink     *shrinkReport        `json:"shrink,omitempty"`
	Trace      *conform.TraceResult `json:"trace,omitempty"`
	Target     string               `json:"target"`
	Platform   string               `json:"platform"`
	Status     string               `json:"status"`
	Saved      conform.Evidence     `json:"saved_evidence"`
	Build      string               `json:"current_build"`
	Contract   string               `json:"current_contract"`
	Model      string               `json:"current_model"`
	Drift      []string             `json:"drift,omitempty"`
	Reproduced int                  `json:"reproduced"`
	Recorded   conform.Comparison   `json:"recorded"`
	Historical conform.Comparison   `json:"against_saved_lean"`
	Current    conform.Comparison   `json:"against_current_lean"`
}

func replayModule(root string, args []string) (any, string, error) {
	return runReplay(root, args, false)
}

func runReplay(root string, args []string, shrink bool) (any, string, error) {
	f := flag.NewFlagSet("replay", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	var opts shrinkOptions
	f.BoolVar(&opts.enabled, "shrink", shrink, "minimize a reproducible failure")
	f.IntVar(&opts.budget, "budget", 32, "candidate budget")
	f.StringVar(&opts.admit, "admit", "", "trusted admission module")
	target := f.String("target", "", "manifest go-conformance target for ITF")
	test := f.String("test", "", "MBT test listed in the target")
	allow := f.Bool("allow-drift", false, "accept changed inputs with a compatible plan")
	// Also accept the common "replay FILE -target ID" spelling.
	if len(args) > 1 && !strings.HasPrefix(args[0], "-") {
		args = append(slices.Clone(args[1:]), args[0])
	}
	if err := f.Parse(args); err != nil || shrink && !opts.enabled || f.NArg() != 1 || opts.budget < 1 || opts.enabled && *allow || !opts.enabled && opts.admit != "" {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["replay"]))
	}
	// Take one snapshot so replacing the file cannot change the cases after validation.
	data, err := os.ReadFile(f.Arg(0))
	if err != nil {
		return nil, "", err
	}
	var header replayHeader
	if err := json.Unmarshal(data, &header); err != nil {
		return nil, "", err
	}
	if header.Kind == "quint_model" {
		return nil, "", errors.New("Quint model counterexample has no MBT driver picks. Inspect the itf and rerun fields in the file")
	}
	if header.Kind == "" && len(header.States) > 0 {
		if *allow || opts.admit != "" {
			return nil, "", errors.New("-allow-drift and -admit are native replay options")
		}
		if opts.enabled && opts.budget > 1024 {
			return nil, "", errors.New("MBT shrink budget must be between 1 and 1024")
		}
		budget := 0
		if opts.enabled {
			budget = 256
			f.Visit(func(set *flag.Flag) {
				if set.Name == "budget" {
					budget = opts.budget
				}
			})
		}
		return replayMBT(root, *target, *test, header.Meta.Vergo.Test, f.Arg(0), data, budget)
	}
	if *target != "" || *test != "" {
		return nil, "", errors.New("-target and -test require an MBT ITF trace")
	}
	var heap *conform.HeapArtifact
	if header.Kind == "heap" {
		if f.NFlag() != 0 || shrink {
			return nil, "", errors.New("heap replay accepts only FILE and --json")
		}
		a, err := conform.DecodeHeapArtifact(data)
		if err != nil {
			return nil, "", err
		}
		heap = &a
		// Reuse manifest selection for single functions. Keep the separate
		// export path closed to heap artifacts.
		header.Kind = ""
	}
	pc, err := header.nativeTarget(root)
	if err != nil {
		return nil, "", err
	}
	r := replayReport{Target: pc.target.Name, Platform: pc.check.Platform, Status: "incomplete"}
	var runErr error
	if err := withVerificationPlatform(pc.check.Platform, func() {
		if heap != nil {
			runErr = r.runHeap(root, pc, *heap)
		} else {
			runErr = r.run(root, pc, data, *allow, opts)
		}
	}); err != nil {
		return nil, "", err
	}
	if runErr != nil {
		return r, "", moduleError("incomplete", runErr)
	}
	r.Status = "passed"
	if r.Current.Mismatched > 0 || (r.Trace != nil && r.Trace.First != nil) {
		r.Status = "diverged"
		runErr = errDivergence
	}
	human := fmt.Sprintf("%s %s: %s, %d/%d reproduced, Go mismatches against saved Lean %d, current Lean %d", r.Target, r.Platform, r.Status, r.Reproduced, r.Current.Compared, r.Historical.Mismatched, r.Current.Mismatched)
	if r.HeapFirst != nil {
		human += fmt.Sprintf(", heap case %q differs", r.HeapFirst.Case.ID)
	}
	if r.Trace != nil {
		human = fmt.Sprintf("%s %s: %s, %d matching historical steps of %d executed", r.Target, r.Platform, r.Status, r.Reproduced, r.Trace.Compared)
		if s := r.Trace.First; s != nil {
			human += fmt.Sprintf(", step %d %s differs at %s", s.Step, s.Action.Method, s.Path)
		}
	}
	if r.Shrink != nil {
		human += fmt.Sprintf(", %d reductions tried", r.Shrink.Attempts)
		if r.Shrink.Artifact != "" {
			human += ", minimized artifact " + r.Shrink.Artifact
		}
	}
	if len(r.Drift) > 0 {
		human += ", changed " + strings.Join(r.Drift, ", ")
	}
	return r, human, runErr
}

type replayHeader struct {
	Kind   string
	States json.RawMessage `json:"states"`
	Meta   struct {
		Vergo struct{ Test string } `json:"vergo"`
	} `json:"#meta"`
	Plans    []struct{ Target, Platform string }
	Version  int
	Plan     struct{ Target, Platform string }
	Evidence struct{ Seed *string }
}

// Resolve both replay and export against the trusted manifest.
func (header replayHeader) nativeTarget(root string) (plannedCheck, error) {
	if header.Kind == "machine-trace" && len(header.Plans) > 0 {
		header.Plan = header.Plans[0]
	} else if header.Kind != "" || len(header.States) > 0 {
		return plannedCheck{}, errors.New("invalid replay kind")
	}
	if header.Version != conform.Version || header.Evidence.Seed == nil || header.Plan.Target == "" || header.Plan.Platform == "" {
		return plannedCheck{}, errors.New("invalid replay header")
	}
	file, err := manifest.Load(root)
	if err != nil {
		return plannedCheck{}, err
	}
	checks, err := verificationPlan(file, []string{header.Plan.Target})
	if err != nil {
		return plannedCheck{}, err
	}
	// The artifact indexes a trusted manifest entry. Only that entry supplies
	// build selectors, environment values, paths, and code to the runners.
	for _, pc := range checks {
		if pc.check.Platform != header.Plan.Platform {
			continue
		}
		if !isLeanEngine(pc.target.Engine) || pc.target.Profile != "auto" || (len(pc.target.Machine) > 0) != (header.Kind == "machine-trace") {
			return plannedCheck{}, errors.New("replay requires a matching auto Lean target")
		}
		return pc, nil
	}
	return plannedCheck{}, errors.New("replay platform is absent from the selected manifest target")
}

func (r *replayReport) run(root string, pc plannedCheck, data []byte, allow bool, opts shrinkOptions) error {
	before, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	r.Build, r.Contract = before.Build, before.Contract
	if len(pc.target.Machine) > 0 {
		return r.runMachine(root, pc, data, allow, opts, before)
	}
	p, err := core.Load(root, pc.target.Package, pc.target.Func)
	if err != nil {
		return err
	}
	plan, err := conform.NewPlan(pc.target, pc.check.Platform, p)
	if err != nil {
		return err
	}
	a, err := plan.Decode(bytes.NewReader(data))
	if err != nil {
		return err
	}
	r.Saved = a.Evidence
	// Generator identity and seed are provenance only. Replay never draws inputs.
	cases := make([]conform.Case, len(a.Records))
	saved := make([]conform.Observation, len(a.Records))
	previous := make([]conform.Observation, len(a.Records))
	for i, record := range a.Records {
		cases[i], saved[i], previous[i] = record.Case, record.Lean, record.Go
	}
	r.Recorded, err = plan.Compare(cases, saved, previous)
	if err != nil {
		return err
	}
	if r.Recorded.Compared != len(cases) {
		return errors.New("saved observations contain rejected or exhausted cases")
	}
	ctx := context.Background()
	lean, _, err := conform.RunLeanChecked(ctx, plan, p, cases, sampleFuel, func(model string) error {
		if err := r.checkModel(model, allow); err != nil {
			return err
		}
		if opts.enabled {
			if len(cases) != 1 || r.Recorded.First == nil {
				return errors.New("shrinking requires one differential failure")
			}
			return opts.prepare(root, &a)
		}
		return nil
	})
	if err != nil {
		return err
	}
	native, err := conform.RunNative(ctx, root, plan, p, cases)
	if err != nil {
		return err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	if before != after {
		return errors.New("build or contract changed during replay")
	}
	r.Historical, err = plan.Compare(cases, saved, native)
	if err != nil {
		return err
	}
	r.Current, err = plan.Compare(cases, lean, native)
	if err != nil {
		return err
	}
	if r.Current.Compared != len(cases) || r.Historical.Compared != len(cases) {
		return errors.New("replay includes exhausted or rejected cases")
	}
	// Both runners guarantee request order. Exact reproduction includes all
	// captured panic details, even if the model only specifies panic status.
	for i, record := range a.Records {
		if sameObservation(record.Go, native[i]) && sameObservation(record.Lean, lean[i]) {
			r.Reproduced++
		}
	}
	if r.witness != nil {
		if len(a.Records) != 1 || r.Recorded.First == nil || r.Reproduced != 1 {
			return errors.New("export requires one reproducible differential failure")
		}
		r.witness.add(plan, p, a.Records[0])
	}
	if opts.enabled {
		if r.Reproduced != 1 {
			return errors.New("original failure did not reproduce")
		}
		return r.shrinkCall(root, pc, before, opts, p, a)
	}
	return nil
}

func (r *replayReport) checkModel(model string, allow bool) error {
	for _, v := range []string{r.Saved.Build, r.Saved.Model, r.Saved.Contract} {
		if b, err := hex.DecodeString(v); err != nil || len(b) != 32 {
			return errors.New("invalid saved SHA-256 fingerprint")
		}
	}
	r.Model = model
	if r.Build != r.Saved.Build {
		r.Drift = append(r.Drift, "build")
	}
	if r.Contract != r.Saved.Contract {
		r.Drift = append(r.Drift, "contract")
	}
	if r.Model != r.Saved.Model {
		r.Drift = append(r.Drift, "model")
	}
	if len(r.Drift) > 0 && !allow {
		return fmt.Errorf("changed %s fingerprint(s), review the changes before replaying with -allow-drift", strings.Join(r.Drift, ", "))
	}
	return nil
}

func sameObservation(a, b conform.Observation) bool {
	return a.ID == b.ID && a.Status == b.Status && a.Fault == b.Fault && slices.Equal(a.Results, b.Results) && slices.Equal(a.PostState, b.PostState)
}
