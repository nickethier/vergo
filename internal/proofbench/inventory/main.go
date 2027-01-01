// Command inventory measures native proof coverage. Its output is diagnostic
// only. No model assignment or certificate establishes a Go source verdict.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"runtime"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/native"
)

type report struct {
	Schema, Go, Target string
	Corpora            []corpus
}
type corpus struct {
	Dir                        string
	DiscoverNS                 int64
	Discovered, Ready, Lowered int
	Outcomes, Blockers         map[string]int
	Rows                       []row
}
type row struct {
	Package, Name, Status        string
	Location                     core.Location
	Outcome                      string
	Blocker                      string             `json:",omitempty"`
	Detail                       string             `json:",omitempty"`
	Goal                         string             `json:",omitempty"`
	Witness                      *engine.Assignment `json:",omitempty"`
	LowerNS, EngineNS, RecheckNS int64
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run() error {
	// Shop is a standalone module excluded from the repository workspace.
	if err := os.Setenv("GOWORK", "off"); err != nil {
		return err
	}
	dirs := os.Args[1:]
	if len(dirs) == 0 {
		dirs = []string{"testdata/rules/shop", "internal/proofbench/testdata/scalar"}
	}
	out := report{Schema: "vergo.native-inventory/v1", Go: runtime.Version(), Target: runtime.GOOS + "/" + runtime.GOARCH}
	for _, dir := range dirs {
		start := time.Now()
		r, err := core.Rules(dir, nil, ".")
		elapsed := time.Since(start)
		if err != nil {
			return fmt.Errorf("%s: %w (%v)", dir, err, r.Errors)
		}
		c, err := measure(context.Background(), r, native.Runner{})
		if err != nil {
			return fmt.Errorf("%s: %w", dir, err)
		}
		c.Dir, c.DiscoverNS = dir, elapsed.Nanoseconds()
		out.Corpora = append(out.Corpora, c)
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	return enc.Encode(out)
}

func measure(ctx context.Context, r core.RuleReport, runner engine.Runner) (corpus, error) {
	c := corpus{Discovered: len(r.Rules), Outcomes: map[string]int{}, Blockers: map[string]int{}}
	if len(r.Errors) > 0 || len(r.Rules) == 0 {
		return corpus{}, fmt.Errorf("incomplete or empty discovery: %v", r.Errors)
	}
	for i, rule := range r.Rules {
		if err := ctx.Err(); err != nil {
			return corpus{}, err
		}
		x := row{Package: rule.Package, Name: rule.Name, Status: rule.Status, Location: rule.Location}
		if rule.Status == core.RuleReady {
			c.Ready++
		}
		start := time.Now()
		goal, kind, err := condition.InventoryGoal(rule)
		x.LowerNS = time.Since(start).Nanoseconds()
		if err != nil {
			x.Outcome, x.Blocker, x.Detail = "blocked", kind, err.Error()
			c.Blockers[kind]++
		} else {
			c.Lowered++
			x.Goal = fmt.Sprintf("%x", goal.ID())
			req := engine.Request{ID: fmt.Sprintf("inventory-%d", i), Goal: goal, Allowed: engine.Native, Policy: engine.RequireNative, Budget: time.Second}
			if err := x.attempt(ctx, req, runner); err != nil {
				return corpus{}, fmt.Errorf("%s: %w", rule.Name, err)
			}
		}
		c.Outcomes[x.Outcome]++
		c.Rows = append(c.Rows, x)
	}
	return c, nil
}

func (x *row) attempt(ctx context.Context, req engine.Request, runner engine.Runner) error {
	start := time.Now()
	a, err := engine.Execute(ctx, req, engine.Native, runner)
	x.EngineNS = time.Since(start).Nanoseconds()
	if err != nil {
		return err
	}
	if a.InvalidEvidence {
		return fmt.Errorf("invalid evidence: %s", a.Reason)
	}
	x.Outcome, x.Detail, x.Witness = string(a.Status), a.Reason, a.Witness
	if a.Status != engine.Candidate {
		return ctx.Err()
	}
	if a.Artifact.Format != native.Format {
		return errors.New("unexpected candidate format")
	}
	start = time.Now()
	_, err = certificate.Check(ctx, req.Goal, a.Artifact.Bytes)
	x.RecheckNS = time.Since(start).Nanoseconds()
	if err != nil {
		return err
	}
	x.Outcome = "checked"
	return nil
}
