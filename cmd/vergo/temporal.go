package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"time"

	"github.com/nickethier/vergo/internal/quint"
)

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
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	r, err := runner.VerifyTemporal(ctx, opts)
	if err != nil {
		return r, "", err
	}
	msg := fmt.Sprintf("Experimental TLC diagnostic for %s, step %s, property %s. Finite model under its declared assumptions. No verification receipt.\n%s (%d distinct states)", opts.Spec, opts.Step, opts.Temporal, r.Status, r.DistinctStates)
	switch r.Status {
	case "no_violation":
		return r, msg, nil
	case "refuted":
		return r, msg + "\n" + r.Witness, fmt.Errorf("temporal violation: %w", errDivergence)
	default:
		return r, "", errors.New("incomplete temporal diagnostic")
	}
}
