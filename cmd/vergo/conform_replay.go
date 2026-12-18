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
	Target     string             `json:"target"`
	Platform   string             `json:"platform"`
	Status     string             `json:"status"`
	Saved      conform.Evidence   `json:"saved_evidence"`
	Build      string             `json:"current_build"`
	Contract   string             `json:"current_contract"`
	Model      string             `json:"current_model"`
	Drift      []string           `json:"drift,omitempty"`
	Reproduced int                `json:"reproduced"`
	Recorded   conform.Comparison `json:"recorded"`
	Historical conform.Comparison `json:"against_saved_lean"`
	Current    conform.Comparison `json:"against_current_lean"`
}

func replayModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("replay", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	allow := f.Bool("allow-drift", false, "accept changed inputs with a compatible plan")
	if err := f.Parse(args); err != nil || f.NArg() != 1 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["replay"]))
	}
	// Take one snapshot so replacing the file cannot change the cases after validation.
	data, err := os.ReadFile(f.Arg(0))
	if err != nil {
		return nil, "", err
	}
	var header struct {
		Version  int
		Plan     struct{ Target, Platform string }
		Evidence struct{ Seed *string }
	}
	if err := json.Unmarshal(data, &header); err != nil {
		return nil, "", err
	}
	if header.Version != conform.Version || header.Evidence.Seed == nil || header.Plan.Target == "" || header.Plan.Platform == "" {
		return nil, "", errors.New("invalid replay header")
	}
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", err
	}
	checks, err := verificationPlan(file, []string{header.Plan.Target})
	if err != nil {
		return nil, "", err
	}
	// The artifact indexes a trusted manifest entry. Only that entry supplies
	// build selectors, environment values, paths, and code to the runners.
	for _, pc := range checks {
		if pc.check.Platform != header.Plan.Platform {
			continue
		}
		if !isLeanEngine(pc.target.Engine) || pc.target.Profile != "auto" || len(pc.target.Machine) > 0 {
			return nil, "", errors.New("replay requires a single auto Lean function")
		}
		r := replayReport{Target: pc.target.Name, Platform: pc.check.Platform, Status: "incomplete"}
		var runErr error
		if err := withVerificationPlatform(pc.check.Platform, func() { runErr = r.run(root, pc, data, *allow) }); err != nil {
			return nil, "", err
		}
		if runErr != nil {
			return r, "", moduleError("incomplete", runErr)
		}
		r.Status = "passed"
		if r.Current.Mismatched > 0 {
			r.Status = "diverged"
			runErr = errDivergence
		}
		human := fmt.Sprintf("%s %s: %s, %d/%d reproduced, Go mismatches against saved Lean %d, current Lean %d", r.Target, r.Platform, r.Status, r.Reproduced, r.Current.Compared, r.Historical.Mismatched, r.Current.Mismatched)
		if len(r.Drift) > 0 {
			human += ", changed " + strings.Join(r.Drift, ", ")
		}
		return r, human, runErr
	}
	return nil, "", errors.New("replay platform is absent from the selected manifest target")
}

func (r *replayReport) run(root string, pc plannedCheck, data []byte, allow bool) error {
	before, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	r.Build, r.Contract = before.Build, before.Contract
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
	for _, v := range []string{a.Evidence.Build, a.Evidence.Model, a.Evidence.Contract} {
		if b, err := hex.DecodeString(v); err != nil || len(b) != 32 {
			return errors.New("invalid saved SHA-256 fingerprint")
		}
	}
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
		r.Model = model
		if r.Build != a.Evidence.Build {
			r.Drift = append(r.Drift, "build")
		}
		if r.Contract != a.Evidence.Contract {
			r.Drift = append(r.Drift, "contract")
		}
		if r.Model != a.Evidence.Model {
			r.Drift = append(r.Drift, "model")
		}
		if len(r.Drift) > 0 && !allow {
			return fmt.Errorf("changed %s fingerprint(s), review the changes before replaying with -allow-drift", strings.Join(r.Drift, ", "))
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
	return nil
}

func sameObservation(a, b conform.Observation) bool {
	return a.ID == b.ID && a.Status == b.Status && a.Fault == b.Fault && slices.Equal(a.Results, b.Results) && slices.Equal(a.PostState, b.PostState)
}
