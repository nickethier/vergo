package quint

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"math/rand/v2"
	"slices"
	"strconv"

	"github.com/nickethier/goint"
	"github.com/nickethier/vergo/pkg/itf"
)

// PlannedStep names an action, and the values that nondet picked for it.
type PlannedStep struct {
	Action string
	Picks  map[string]any
}

// ReplanOpts asks for runs that follow a plan. A plan lists indexes into Steps,
// in the order in which the actions should run.
type ReplanOpts struct {
	Spec, Main, Invariant, OutDir string
	Steps                         []PlannedStep
	Plans                         [][]int
	Samples                       int
	Seed                          string
}

// maxWays limits how many ways through one step Replan looks at.
const maxWays = 100_000

// planned is a way through a step that a plan can take. kept counts the picks
// that are the same as in the plan.
type planned struct {
	goint.Way
	kept  int
	after *planNode
}

// planNode is a state that a run has reached. It keeps the ways out of it, since
// many runs start alike.
type planNode struct {
	state *goint.State
	ways  map[int][]planned // By the index of the planned step.
}

// Replan returns runs of the model that take the actions of a plan. Each sample
// follows one of the plans. Half of them also keep as many picks as possible, and
// the others pick anew. Runs that cannot finish their plan, because the model
// does not allow the next action, are left out. The shortest come first.
func (Goint) Replan(ctx context.Context, opts ReplanOpts) (*GenerateResult, error) {
	if len(opts.Plans) == 0 || opts.Samples <= 0 {
		return nil, errors.New("replanning requires a plan and a positive number of samples")
	}
	for _, p := range opts.Plans {
		for _, i := range p {
			if i < 0 || i >= len(opts.Steps) {
				return nil, fmt.Errorf("a plan has no step %d", i)
			}
		}
	}
	if err := newTraceDir(opts.OutDir); err != nil {
		return nil, err
	}
	seed, err := parseSeed(opts.Seed)
	if err != nil {
		return nil, err
	}
	m, err := load(ctx, goint.Spec{File: opts.Spec, Module: opts.Main, Invariants: invariants(opts.Invariant)})
	if err != nil {
		return nil, err
	}
	wanted := make([]map[string]string, len(opts.Steps))
	for i, s := range opts.Steps {
		wanted[i] = map[string]string{}
		for name, v := range s.Picks {
			wanted[i][name] = itf.Format(v)
		}
	}
	// ways lists the ways to take step i, or the initial ones for i = -1.
	ways := func(n *planNode, i int) ([]planned, error) {
		if found, ok := n.ways[i]; ok {
			return found, nil
		}
		var out []planned
		seen := 0
		for w, err := range m.Next(ctx, n.state) {
			if err != nil {
				return nil, modelErrors(err)
			}
			if seen++; seen > maxWays {
				return nil, fmt.Errorf("a step of the model has more than %d ways to go on", maxWays)
			}
			p := planned{Way: w}
			if i >= 0 {
				if actionName(w.Step, false) != ShortName(opts.Steps[i].Action) {
					continue
				}
				for _, pick := range w.Picks {
					want, ok := wanted[i][pick.Name]
					if !ok {
						continue
					}
					got, err := formatted(pick)
					if err != nil {
						return nil, err
					}
					if got == want {
						p.kept++
					}
				}
			}
			out = append(out, p)
		}
		n.ways[i] = out
		return out, nil
	}
	random := rand.New(rand.NewPCG(seed, 0))
	root := &planNode{ways: map[int][]planned{}}
	var runs []*goint.Trace
	for k := range opts.Samples {
		plan, keep := opts.Plans[k%len(opts.Plans)], k/len(opts.Plans)%2 == 0
		run, at := &goint.Trace{}, root
		for _, i := range slices.Insert(slices.Clone(plan), 0, -1) {
			next, err := ways(at, i)
			if err != nil {
				return nil, err
			}
			best := 0
			for _, w := range next {
				best = max(best, w.kept)
			}
			var choices []int
			for j, w := range next {
				if !keep || w.kept == best {
					choices = append(choices, j)
				}
			}
			if len(choices) == 0 {
				break
			}
			w := &next[choices[random.IntN(len(choices))]]
			if w.after == nil {
				broken, err := m.Violated(w.To)
				if err != nil {
					return nil, modelErrors(err)
				}
				w.after = &planNode{state: w.To, ways: map[int][]planned{}}
				if len(broken) > 0 {
					// A test never runs such a step, so nothing follows it here.
					w.after = &planNode{}
				}
			}
			if w.after.state == nil {
				break
			}
			run.States, run.Steps = append(run.States, w.To), append(run.Steps, w.Step)
			at = w.after
		}
		if len(run.States) == len(plan)+1 {
			runs = append(runs, run)
		}
	}
	slices.SortStableFunc(runs, func(a, b *goint.Trace) int { return cmp.Compare(len(a.States), len(b.States)) })
	files, err := m.write(opts.OutDir, "ok", runs...)
	if err != nil {
		return nil, err
	}
	return &GenerateResult{files, strconv.FormatUint(seed, 10)}, nil
}

func formatted(n goint.Named) (string, error) {
	raw, err := n.Value()
	if err != nil {
		return "", err
	}
	tr, err := itf.Parse([]byte(`{"#meta":{"format":"ITF"},"vars":["v"],"states":[{"v":` + string(raw) + `}]}`))
	if err != nil {
		return "", fmt.Errorf("read the pick %s: %w", n.Name, err)
	}
	v, _ := tr.States[0].Var("v")
	return itf.Format(v), nil
}
