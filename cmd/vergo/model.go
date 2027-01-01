package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

const modelUsage = `vergo model <sim|verify> -spec FILE -invariant INV
vergo model add [NAME...] [-dir DIR]
  sim    [-module M] -invariant INV [-observe a,b] [-samples N] [-max-steps K] [-seed S] [--json]
  verify [-module M] -invariant INV [-max-steps K] [-backend goint|apalache] [--json]
Checks a model on its own, without vergo.yaml. sim tries random runs. verify tries every run of up to K steps.
verify uses goint, which visits each state. Apalache can also check a model that chooses from a set without an end, such as Int. It is slower and needs Java 21.
If the invariant is false in some state, both print the steps that lead there and save them in .vergo/failures/.
With --json, both print a report.
add copies ready-made parts for a model, such as a network that loses messages. Without a name, it lists them.`

type modelObservation struct {
	Name       string `json:"name"`
	Reached    bool   `json:"reached"`
	DurationMS int64  `json:"duration_ms"`
}

func runModel(args []string, w io.Writer) error {
	if slices.ContainsFunc(args, asksForHelp) {
		_, err := fmt.Fprintln(w, modelUsage)
		return err
	}
	if len(args) > 0 && args[0] == "add" {
		return addModelParts(args[1:], w)
	}
	isJSON := func(arg string) bool { return isJSONFlag(arg) || arg == "-json" }
	asJSON := slices.ContainsFunc(args, isJSON)
	args = slices.DeleteFunc(slices.Clone(args), isJSON)
	if len(args) == 0 || (args[0] != "sim" && args[0] != "verify") {
		return errors.New(modelUsage)
	}
	sim := args[0] == "sim"
	f := flag.NewFlagSet("model "+args[0], flag.ContinueOnError)
	f.SetOutput(io.Discard)
	spec := f.String("spec", "", "Quint specification file")
	module := f.String("module", "", "Quint main module")
	invariant := f.String("invariant", "", "Quint invariant name")
	steps := defaultBMCSteps
	var samples int
	var seed string
	var goals []string
	var backend string
	if sim {
		steps = defaultSimSteps
		f.IntVar(&samples, "samples", defaultSamples, "maximum number of samples")
		f.StringVar(&seed, "seed", "", "Quint random seed")
		f.Func("observe", "comma-separated Quint observation names (repeatable)", func(value string) error {
			for _, part := range strings.Split(value, ",") {
				goal := strings.TrimSpace(part)
				if goal == "" {
					return errors.New("-observe requires nonempty observation names")
				}
				goals = append(goals, goal)
			}
			return nil
		})
	} else {
		f.StringVar(&backend, "backend", quint.BackendGoint, "goint or apalache")
	}
	f.IntVar(&steps, "max-steps", steps, "maximum number of steps")
	if err := f.Parse(args[1:]); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			_, err = fmt.Fprintln(w, modelUsage)
		}
		return err
	}
	if f.NArg() != 0 {
		return fmt.Errorf("unexpected argument %q", f.Arg(0))
	}
	if strings.TrimSpace(*spec) == "" {
		return errors.New("-spec FILE is required")
	}
	if strings.TrimSpace(*invariant) == "" {
		return errors.New("-invariant INV is required")
	}
	if !sim && backend != quint.BackendGoint && backend != quint.BackendApalache {
		return errors.New("-backend must be goint or apalache")
	}
	if steps <= 0 || (sim && samples <= 0) {
		return errors.New("-max-steps and -samples (sim only) must be positive")
	}

	start := time.Now()
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	tier := "checked_bounded"
	trust := "Bounded check up to max_steps; not an unbounded proof or a Go conformance check."
	domain := map[string]any{"max_steps": steps}
	receipt := map[string]any{
		"version": 1, "action": "model_" + args[0], "status": "error",
		"spec": *spec, "module": *module, "invariant": *invariant, "domain": domain,
	}
	if sim {
		tier = "simulated"
		trust = "Simulation is bounded sampling; not an unbounded proof or a Go conformance check."
		domain["samples"], domain["seed"] = samples, seed
		receipt["observations"] = []modelObservation{}
	}
	receipt["tier"], receipt["trust_boundary"] = tier, trust

	err := func() error {
		runner, err := quint.Resolve()
		if err != nil {
			return err
		}
		ver, err := runner.Version(ctx)
		if err != nil {
			return err
		}
		receipt["engine"] = "quint " + ver
		var bounded quint.BoundedChecker
		if !sim {
			var gointVersion string
			if bounded, gointVersion, _, err = resolveBounded(backend, runner); err != nil {
				return err
			}
			receipt["backend"] = strings.TrimSpace(backend + " " + gointVersion)
		}
		before, beforeFiles, err := quint.SpecClosureSHA256(*spec)
		if err != nil {
			return fmt.Errorf("hash Quint spec: %w", err)
		}
		receipt["spec_sha256"] = before
		receipt["spec_files_sha256"] = beforeFiles
		if err := runner.Typecheck(ctx, *spec); err != nil {
			return err
		}
		status := "error"
		var checkErr error
		var failure *quint.ModelFailure
		if sim {
			opts := quint.SimOpts{Spec: *spec, Main: *module, Invariant: *invariant, Samples: samples, MaxSteps: steps, Seed: seed, NameSteps: true}
			result, err := runner.Simulate(ctx, opts)
			if err != nil {
				checkErr = err
			} else {
				failure = result.Failure
				status, checkErr = checkModelGoals(ctx, runner, opts, result, goals, receipt, domain)
				if status == "simulated" && result.Longest == 0 {
					status, checkErr = "vacuous_spec", errors.New(quint.NoSteps)
				}
			}
		} else {
			result, err := bounded.VerifyBMC(ctx, quint.BMCOpts{Spec: *spec, Main: *module, Invariant: *invariant, MaxSteps: steps})
			if err != nil {
				checkErr = err
			} else {
				status, failure = result.Status, result.Failure
				if status == "checked_bounded" && result.Stuck {
					status, checkErr = "vacuous_spec", errors.New(quint.StuckModel)
				}
			}
		}
		after, _, err := quint.SpecClosureSHA256(*spec)
		if err != nil {
			return fmt.Errorf("re-hash Quint spec: %w", err)
		}
		if before != after {
			return errors.New("Quint spec changed during verification")
		}
		receipt["status"] = status
		if status == "refuted" {
			saved, err := quint.SaveCounterexample(".", *spec, *module, *invariant, before, ver, failure)
			if err != nil {
				return fmt.Errorf("Quint found an invariant violation but could not save the counterexample: %w", err)
			}
			receipt["counterexample"] = saved
			return errors.New(refutedText(*invariant, failure, saved))
		}
		return checkErr
	}()
	if err != nil {
		receipt["error"] = err.Error()
	}
	receipt["duration_ms"] = time.Since(start).Milliseconds()
	if !asJSON {
		if err == nil {
			_, err = fmt.Fprintln(w, modelPassed(sim, *invariant, steps, samples, domain["seed"], goals))
		}
		return err
	}
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	if encodeErr := enc.Encode(receipt); encodeErr != nil {
		return encodeErr
	}
	return err
}

func modelPassed(sim bool, invariant string, steps, samples int, seed any, goals []string) string {
	if !sim {
		return fmt.Sprintf("✓ the model kept its invariant in every run of up to %d steps\n  The invariant is %s. Longer runs can still break it. This checks the model, not Go code.", steps, invariant)
	}
	text := fmt.Sprintf("✓ random runs of the model found no violation\n  The invariant %s held in %d random runs of up to %d steps. The seed was %v.", invariant, samples, steps, seed)
	if len(goals) > 0 {
		text += "\n  Runs reached " + strings.Join(goals, ", ") + "."
	}
	return text + "\n  This is a test of the model, not a proof, and it does not check Go code."
}

func checkModelGoals(ctx context.Context, runner *quint.Runner, opts quint.SimOpts, result *quint.SimResult, goals []string, receipt, domain map[string]any) (string, error) {
	domain["seed"] = result.Seed
	if result.Status == "refuted" || len(goals) == 0 {
		return result.Status, nil
	}
	results, err := runner.CheckObservations(ctx, opts.Spec, opts.Main, goals, opts.Samples, opts.MaxSteps, result.Seed)
	if err != nil {
		return "error", err
	}
	observations := make([]modelObservation, 0, len(results))
	var unreached []string
	for _, observation := range results {
		observations = append(observations, modelObservation{observation.Name, observation.Reached, observation.Duration.Milliseconds()})
		if !observation.Reached {
			unreached = append(unreached, observation.Name)
		}
	}
	receipt["observations"] = observations
	if len(unreached) != 0 {
		receipt["unreached_observations"] = unreached
		return "vacuous_spec", fmt.Errorf("Quint did not reach observations: %s", strings.Join(unreached, ", "))
	}
	return result.Status, nil
}
