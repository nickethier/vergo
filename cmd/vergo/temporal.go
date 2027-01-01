package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"time"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

type temporalReport struct {
	quint.TemporalResult
	Scope   string `json:"scope"`
	Timeout string `json:"timeout"`
}

const temporalScope = "Experimental diagnostic for a finite model. Review fairness and trigger reachability. Deadlock checking is disabled. No Go liveness guarantee or verification receipt."

func temporalModule(args []string) (any, string, error) {
	f := flag.NewFlagSet("temporal", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	var opts quint.TemporalOpts
	f.StringVar(&opts.Spec, "spec", "", "Quint specification")
	f.StringVar(&opts.Main, "module", "", "main module")
	f.StringVar(&opts.Init, "init", "init", "initialization")
	f.StringVar(&opts.Step, "step", "step", "step action")
	f.StringVar(&opts.Temporal, "property", "", "temporal property")
	timeout := f.Duration("timeout", 2*time.Minute, "diagnostic timeout")
	if f.Parse(args) != nil || f.NArg() != 0 || opts.Spec == "" || opts.Temporal == "" || *timeout <= 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["temporal"]))
	}
	runner, err := quint.Resolve()
	if err != nil {
		return nil, "", err
	}
	goint, err := quint.ResolveGoint()
	if err != nil {
		return nil, "", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	result, err := goint.VerifyTemporal(ctx, runner, opts)
	r := temporalReport{result, temporalScope, timeout.String()}
	msg := fmt.Sprintf("%s\n%s (%s) init=%s step=%s property=%s timeout=%s", r.Scope, r.Spec, r.Main, r.Init, r.Step, r.Temporal, r.Timeout)
	if r.Formula != "" {
		msg += "\n" + r.Temporal + " = " + r.Formula
	}
	if r.SpecSHA256 != "" {
		msg += "\nspec_sha256=" + r.SpecSHA256
	}
	if err != nil {
		return r, msg + "\nincomplete", err
	}
	msg += fmt.Sprintf("\n%s (%d distinct states)", r.Status, r.DistinctStates)
	for _, warning := range r.Warnings {
		msg += "\nwarning: " + warning
	}
	switch r.Status {
	case "no_violation":
		return r, msg, nil
	case "refuted":
		return r, msg + "\n" + r.Witness, fmt.Errorf("temporal violation: %w", errDivergence)
	default:
		return r, "", errors.New("incomplete temporal diagnostic")
	}
}
