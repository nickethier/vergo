package conform

import (
	"crypto/sha256"
	"fmt"
	"math/rand/v2"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

const TraceGeneratorVersion = 1

// Machine shares the selected value methods' typed plans and generated Lean
// module. The first returned record becomes that runner's next input.
type Machine struct {
	roots         []*core.Program
	plans         []Plan
	state         []Field
	model, driver string
}

func NewMachine(t manifest.Target, platform string, roots []*core.Program) (*Machine, error) {
	if len(t.Machine) == 0 || len(roots) != len(t.Machine) || t.Func != "" {
		return nil, fmt.Errorf("expected a manifest machine with matching roots")
	}
	m := &Machine{roots: roots}
	for i, p := range roots {
		target := t
		target.Func, target.Machine = t.Machine[i], nil
		plan, err := NewPlan(target, platform, p)
		if err != nil {
			return nil, err
		}
		if !plan.Receiver || p.WritableReceiver || p.ReadOnlyReceiver {
			return nil, fmt.Errorf("%s: expected a value method", target.Func)
		}
		m.plans = append(m.plans, plan)
	}
	model, _, abis, err := core.RenderMachineWithInterfaces(roots)
	if err != nil {
		return nil, err
	}
	m.model = model
	m.state = m.plans[0].Inputs[:len(roots[0].Records[roots[0].Inputs[0]].Fields)]
	m.driver, err = machineLeanDriver(m.plans, abis)
	if err != nil {
		return nil, err
	}
	return m, nil
}

func (m *Machine) ModelDigest() string { return fmt.Sprintf("%x", sha256.Sum256([]byte(m.model))) }

type Action struct {
	Method string   `json:"method"`
	Args   []string `json:"args"`
}

// TraceOptions callbacks use one-based trace/step numbers and canonical values.
// Enabled supplies concrete legal choices from the model pre-state. Observe
// can check additional domain invariants, but cannot change the next state.
type TraceOptions struct {
	Oracle        *string // Optional standalone Lean source.
	history       historyCheck
	Seed          uint64
	Traces, Depth int
	Initial       func(trace int) ([]string, error)
	Enabled       func(trace, step int, state []string) ([]Action, error)
	Observe       func(TraceStep) error
}

type TraceStep struct {
	Trace    int         `json:"trace"`
	Step     int         `json:"step"`
	GoBefore []string    `json:"go_before,omitempty"`
	Before   []string    `json:"before"`
	Action   Action      `json:"action"`
	Lean     Observation `json:"lean"`
	Go       Observation `json:"go"`
	Path     string      `json:"path,omitempty"`
}

type TraceFailure struct {
	Plans   []Plan      `json:"plans"`
	Initial []string    `json:"initial"`
	Prefix  []TraceStep `json:"prefix"`
}

type TraceResult struct {
	Oracle    *TraceOracleResult `json:"oracle,omitempty"`
	Completed int                `json:"completed_traces"`
	Compared  int                `json:"compared_steps"`
	First     *TraceStep         `json:"first,omitempty"`
	Failure   *TraceFailure      `json:"-"`
}

func (m *Machine) drive(opts TraceOptions, lean, native stepRunner, out *TraceResult) error {
	p := m.plans[0]
	key := fmt.Sprintf("trace/%d/%d/%q/%q/%q", TraceGeneratorVersion, opts.Seed, p.Target, p.Package, p.Platform)
	rng := rand.NewChaCha8(sha256.Sum256([]byte(key)))
	for trace := 1; trace <= opts.Traces; trace++ {
		var initial []string
		if opts.Initial != nil {
			s, err := opts.Initial(trace)
			if err != nil {
				return err
			}
			initial = slices.Clone(s)
		} else {
			for i, f := range m.state {
				initial = append(initial, draw(f, trace-1, i, rng))
			}
		}
		if err := validateValues(m.state, initial); err != nil {
			return fmt.Errorf("trace %d initial: %w", trace, err)
		}
		lstate, gstate := slices.Clone(initial), slices.Clone(initial)
		if opts.history != nil {
			verdict, err := opts.history(fmt.Sprintf("%d/0", trace), initial, Action{}, Observation{}, Observation{})
			if err != nil {
				return fmt.Errorf("initial oracle trace %d: %w", trace, err)
			}
			if verdict != "" {
				out.Oracle.Backend = "both"
				out.First = &TraceStep{Trace: trace, Before: initial, GoBefore: initial, Path: "oracle.initial"}
				out.Failure = &TraceFailure{m.plans, initial, []TraceStep{}}
				return nil
			}
		}
		var prefix []TraceStep
		for step := 1; step <= opts.Depth; step++ {
			plan, action, err := m.selectAction(opts, trace, step, lstate, rng)
			if err != nil {
				return fmt.Errorf("trace %d step %d: %w", trace, step, err)
			}
			id := fmt.Sprintf("%d/%d", trace, step)
			lc := Case{Version, id, slices.Concat(lstate, action.Args)}
			gc := Case{Version, id, slices.Concat(gstate, action.Args)}
			l, err := lean(plan, lc)
			if err != nil {
				return fmt.Errorf("Lean %s: %w", id, err)
			}
			g, err := native(plan, gc)
			if err != nil {
				return fmt.Errorf("Go %s: %w", id, err)
			}
			cmp, err := plan.Compare([]Case{lc}, []Observation{l}, []Observation{g})
			if err != nil {
				return err
			}
			if cmp.Compared != 1 {
				return fmt.Errorf("incomplete transition %s", id)
			}
			out.Compared++
			row := TraceStep{Trace: trace, Step: step, Before: lstate, Action: action, Lean: l, Go: g, Path: cmp.Path}
			stop := cmp.First != nil
			if opts.history != nil {
				row.GoBefore = gstate
				verdict, err := opts.history(id, nil, action, l, g)
				if err != nil {
					return fmt.Errorf("trace oracle %s: %w", id, err)
				}
				if stop {
					out.Oracle.Differences++
				}
				out.Oracle.Checked++
				stop = verdict != ""
				if stop {
					out.Oracle.Backend = verdict
					row.Path = "oracle.transition"
				} else if l.Status != core.Returned || g.Status != core.Returned {
					return fmt.Errorf("no successor after accepted panic at %s", id)
				}
			}
			prefix = append(prefix, row)
			if stop {
				out.First = &row
				out.Failure = &TraceFailure{m.plans, initial, prefix}
				return nil
			}
			if l.Status != core.Returned {
				return fmt.Errorf("no successor state %s", id)
			}
			if opts.Observe != nil {
				row.GoBefore = slices.Clone(row.GoBefore)
				row.Before = slices.Clone(row.Before)
				row.Action.Args = slices.Clone(row.Action.Args)
				row.Lean.Results = slices.Clone(l.Results)
				row.Go.Results = slices.Clone(g.Results)
				if err := opts.Observe(row); err != nil {
					return fmt.Errorf("observe %s: %w", id, err)
				}
			}
			lstate, gstate = l.Results[:len(m.state)], g.Results[:len(m.state)]
		}
		out.Completed++
	}
	return nil
}

func (m *Machine) selectAction(opts TraceOptions, trace, step int, state []string, rng *rand.ChaCha8) (Plan, Action, error) {
	if opts.Enabled != nil {
		choices, err := opts.Enabled(trace, step, slices.Clone(state))
		if err != nil {
			return Plan{}, Action{}, err
		}
		if len(choices) == 0 {
			return Plan{}, Action{}, fmt.Errorf("no enabled action")
		}
		a := choices[rng.Uint64()%uint64(len(choices))]
		for _, p := range m.plans {
			if p.Function == a.Method {
				a.Args = slices.Clone(a.Args)
				return p, a, validateValues(p.Inputs[len(m.state):], a.Args)
			}
		}
		return Plan{}, Action{}, fmt.Errorf("unknown action %q", a.Method)
	}
	// Manifest machines are total dispatchers. A returned false is a valid
	// transition. Bias one in four draws to a matching receiver field.
	p := m.plans[rng.Uint64()%uint64(len(m.plans))]
	a := Action{Method: p.Function}
	for i, f := range p.Inputs[len(m.state):] {
		v := draw(f, (trace-1)*opts.Depth+step-1, i, rng)
		if rng.Uint64()%4 == 0 {
			for j, s := range m.state {
				if s.Type == f.Type {
					v = state[j]
					break
				}
			}
		}
		a.Args = append(a.Args, v)
	}
	return p, a, nil
}
