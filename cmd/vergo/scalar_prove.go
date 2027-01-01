package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"regexp"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/incremental"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/scalar"
)

const proveHelp = `vergo prove -policy native|lean|both|replay [-run REGEXP] [-timeout 2m] [-cache DIR] [-receipt FILE | -compare FILE] [-confirm-go] [PACKAGE] [--json]
Check total scalar Go rules with an explicit proof policy. Uses the module root and selects . by default. A missing required check fails. Both requires independent native and Lean evidence. Replay requires Lean to check the native derivation. Only -confirm-go executes trusted Go code to reproduce a model witness. Receipt files are separate from vergo verify. Comparison always runs fresh checks.`

func proveModule(root string, args []string) (any, string, error) {
	fs := flag.NewFlagSet("prove", flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	policy := fs.String("policy", "", "required proof policy")
	run := fs.String("run", "", "rule filter")
	timeout := fs.Duration("timeout", 2*time.Minute, "total budget")
	cache := fs.String("cache", "", "private artifact directory")
	receipt := fs.String("receipt", "", "write a new checked receipt")
	compare := fs.String("compare", "", "require a matching receipt")
	confirm := fs.Bool("confirm-go", false, "execute a trusted Go witness")
	if err := fs.Parse(args); err != nil {
		return nil, "", err
	}
	if fs.NArg() > 1 || *timeout <= 0 || (*receipt != "" && *compare != "") {
		return nil, "", errors.New(proveHelp)
	}
	pattern := "."
	if fs.NArg() > 0 {
		pattern = fs.Arg(0)
	}
	filter, err := regexp.Compile(*run)
	if err != nil {
		return nil, "", err
	}
	ctx, cancel := context.WithTimeout(context.Background(), *timeout)
	defer cancel()
	opts := incremental.Options{Policy: engine.Policy(*policy), CacheDir: *cache, Budget: *timeout}
	switch opts.Policy {
	case engine.RequireNative:
	case engine.RequireLean, engine.RequireBoth, engine.RequireReplay:
		opts.Lean, err = leanengine.New(ctx, leanengine.Persistent)
		if err != nil {
			return nil, "", err
		}
		defer opts.Lean.Close()
	default:
		return nil, "", errors.New("choose -policy native, lean, both or replay")
	}
	result, err := scalar.Verify(ctx, incremental.Selection{Dir: root, Run: filter, Patterns: []string{pattern}}, opts, *confirm)
	if err != nil {
		return nil, "", err
	}
	if result.Receipt == nil {
		return result, strings.Join(result.Diagnostics, "\n"), fmt.Errorf("scalar plan %s", result.Decision)
	}
	if *compare != "" {
		f, err := os.Open(*compare)
		if err != nil {
			return nil, "", err
		}
		defer f.Close()
		if err = result.Compare(f); err != nil {
			return nil, "", err
		}
	}
	if *receipt != "" {
		b, err := result.Bytes()
		if err != nil {
			return nil, "", err
		}
		f, err := os.OpenFile(*receipt, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
		if err != nil {
			return nil, "", err
		}
		_, err = f.Write(b)
		if err = errors.Join(err, f.Close()); err != nil {
			return nil, "", err
		}
	}
	return result, fmt.Sprintf("%s checked %d scalar rules, %d obligations, %d reused candidates", opts.Policy, len(result.Receipt.Roots), len(result.Receipt.Claims), result.Reused), nil
}
