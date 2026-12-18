package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"strings"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
)

type traceReport struct {
	Target    string `json:"target"`
	Platform  string `json:"platform"`
	Status    string `json:"status"`
	Requested int    `json:"requested_traces"`
	Depth     int    `json:"depth"`
	conform.TraceResult
	Evidence  conform.Evidence `json:"evidence"`
	OracleSHA string           `json:"oracle_sha256,omitempty"`
	Artifact  string           `json:"artifact,omitempty"`
	samplingProof
	Error string `json:"error,omitempty"`
}

func conformTraces(root string, checks []plannedCheck, receipts *os.Root, oraclePath string, opts conform.TraceOptions) (any, string, error) {
	var reports []traceReport
	var human strings.Builder
	var failed, incomplete bool
	for _, pc := range checks {
		r := traceReport{Target: pc.check.Target, Platform: pc.check.Platform, Requested: opts.Traces, Depth: opts.Depth, Status: "incomplete",
			Evidence: conform.Evidence{Seed: opts.Seed, Generator: conform.TraceGeneratorVersion}}
		var runErr error
		if oraclePath != "" {
			o := oracleReport{Path: oraclePath}
			runErr = o.load(root)
			opts.Oracle = &o.source
			r.OracleSHA = o.SHA256
		}
		if runErr == nil {
			if e := withVerificationPlatform(r.Platform, func() { runErr = runTraceTarget(root, pc, opts, &r) }); e != nil {
				runErr = e
			}
		}
		r.samplingProof = pc.samplingStatus(root, receipts, r.Evidence)
		switch {
		case runErr != nil:
			r.Error = relativeDiagnostic(root, runErr.Error())
			incomplete = true
		case r.First != nil && r.Oracle != nil:
			r.Status = "oracle_violation"
			failed = true
		case r.First != nil:
			r.Status = "diverged"
			failed = true
		case r.Completed != opts.Traces:
			r.Error = "incomplete trace budget"
			incomplete = true
		default:
			r.Status = "passed"
		}
		reports = append(reports, r)
		fmt.Fprintf(&human, "%s %s: %s, %d/%d traces complete, %d steps compared, seed %d, translation %s, proof %s (%s)\n", r.Target, r.Platform, r.Status, r.Completed, r.Requested, r.Compared, opts.Seed, r.Translation, r.Property, r.Freshness)
		if o := r.Oracle; o != nil {
			fmt.Fprintf(&human, "  oracle %s, %d steps checked, %d differing steps (refinement unchecked)\n", oraclePath, o.Checked, o.Differences)
			if o.Backend != "" {
				fmt.Fprintf(&human, "  first violation: %s\n", o.Backend)
			}
		}
		if s := r.First; s != nil && s.Step == 0 {
			fmt.Fprintf(&human, "  trace %d rejected initial state %v, artifact %s\n", s.Trace, s.Before, r.Artifact)
		} else if s != nil && r.Oracle != nil {
			fmt.Fprintf(&human, "  trace %d step %d, Lean pre-state %v, Go pre-state %v, %s %v violates oracle, artifact %s\n", s.Trace, s.Step, s.Before, s.GoBefore, s.Action.Method, s.Action.Args, r.Artifact)
		} else if s != nil {
			fmt.Fprintf(&human, "  trace %d step %d from %v, %s %v differs at %s, artifact %s\n", s.Trace, s.Step, s.Before, s.Action.Method, s.Action.Args, s.Path, r.Artifact)
		}
		if r.Error != "" {
			fmt.Fprintf(&human, "  %s\n", r.Error)
		}
	}
	var resultErr error
	if incomplete {
		resultErr = moduleError("incomplete", errors.New("machine conformance incomplete"))
	} else if failed {
		resultErr = errDivergence
	}
	return reports, human.String(), resultErr
}

func runTraceTarget(root string, pc plannedCheck, opts conform.TraceOptions, r *traceReport) error {
	t := pc.target
	if t.Profile != "auto" || len(t.Machine) == 0 {
		return errors.New("-traces requires an auto machine target")
	}
	before, err := sampleEvidence(root, pc)
	r.Evidence.Build, r.Evidence.Contract = before.Build, before.Contract
	if err != nil {
		return err
	}
	roots, err := core.LoadRoots(root, t.Package, t.Machine)
	if err != nil {
		return err
	}
	m, err := conform.NewMachine(t, r.Platform, roots)
	if err != nil {
		return err
	}
	r.Evidence.Model = m.ModelDigest()
	r.TraceResult, err = m.Run(context.Background(), root, opts)
	if err != nil {
		return err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	if before != after {
		return errors.New("build or contract changed during traces")
	}
	if r.Failure != nil && r.Oracle != nil {
		r.Artifact, err = saveMismatch(root, struct {
			Kind     string                     `json:"kind"`
			Version  int                        `json:"version"`
			Evidence conform.Evidence           `json:"evidence"`
			SHA      string                     `json:"oracle_sha256"`
			Oracle   *conform.TraceOracleResult `json:"oracle"`
			*conform.TraceFailure
		}{"machine-oracle-trace", 1, r.Evidence, r.OracleSHA, r.Oracle, r.Failure})
		return err
	}
	if r.Failure != nil {
		r.Artifact, err = saveMismatch(root, conform.TraceArtifact{Kind: "machine-trace", Version: 1, Evidence: r.Evidence, TraceFailure: r.Failure})
	}
	return err
}
