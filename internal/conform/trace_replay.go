package conform

import (
	"fmt"
	"reflect"
	"slices"

	"github.com/nickethier/vergo/internal/core"
)

type TraceArtifact struct {
	Kind     string   `json:"kind"`
	Version  int      `json:"version"`
	Evidence Evidence `json:"evidence"`
	*TraceFailure
}

// ValidateFailure checks the stored prefix against the manifest's machine.
// Neither the stored plan nor any expected output becomes executable input.
func (m *Machine) ValidateFailure(f *TraceFailure) (Example, error) {
	if f == nil || len(f.Prefix) == 0 || !reflect.DeepEqual(f.Plans, m.plans) {
		return Example{}, fmt.Errorf("incompatible or empty trace")
	}
	x := Example{Initial: f.Initial}
	if err := validateValues(m.state, x.Initial); err != nil {
		return Example{}, err
	}
	trace := f.Prefix[0].Trace
	state := x.Initial
	for i, s := range f.Prefix {
		if trace < 1 || s.Trace != trace || s.Step != i+1 || !slices.Equal(s.Before, state) {
			return Example{}, fmt.Errorf("inconsistent trace step %d", i+1)
		}
		j := slices.IndexFunc(m.plans, func(p Plan) bool { return p.Function == s.Action.Method })
		if j < 0 {
			return Example{}, fmt.Errorf("unknown trace action %q", s.Action.Method)
		}
		c := Case{Version, fmt.Sprintf("%d/%d", trace, i+1), slices.Concat(state, s.Action.Args)}
		cmp, err := m.plans[j].Compare([]Case{c}, []Observation{s.Lean}, []Observation{s.Go})
		if err != nil {
			return Example{}, err
		}
		if cmp.Compared != 1 || s.Path != cmp.Path || (cmp.First != nil) != (i == len(f.Prefix)-1) {
			return Example{}, fmt.Errorf("invalid saved discrepancy at step %d", i+1)
		}
		if cmp.First == nil {
			if s.Lean.Status != core.Returned {
				return Example{}, fmt.Errorf("missing successor state")
			}
			state = s.Lean.Results[:len(m.state)]
		}
		x.Actions = append(x.Actions, s.Action)
	}
	return x, nil
}

// TraceOptions resets both runners and executes only the specified actions.
func (x Example) TraceOptions(observe func(TraceStep) error) TraceOptions {
	return TraceOptions{Traces: 1, Depth: len(x.Actions),
		Initial: func(int) ([]string, error) { return x.Initial, nil },
		Enabled: func(_, step int, _ []string) ([]Action, error) { return []Action{x.Actions[step-1]}, nil },
		Observe: observe}
}
