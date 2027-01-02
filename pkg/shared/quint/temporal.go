package quint

import (
	"context"
	"errors"
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/goint"
	"github.com/nickethier/vergo/pkg/itf"
)

// TemporalOpts selects one named temporal formula in a trusted finite model.
// Fairness assumptions belong to the formula itself.
type TemporalOpts struct {
	Spec     string `json:"spec"`
	Main     string `json:"main"`
	Init     string `json:"init"`
	Step     string `json:"step"`
	Temporal string `json:"temporal"`
}

// TemporalResult is diagnostic only. LoopTo is the state that a violation goes
// back to, counting the initial state as zero, as Witness does. It is nil
// without a violation. A violation that stays in a state for ever loops back to
// the last one.
type TemporalResult struct {
	TemporalOpts
	Status string `json:"status"`
	// Formula is the definition of the property, as the model has it.
	Formula        string `json:"formula,omitempty"`
	DistinctStates int    `json:"distinct_states,omitempty"`
	LoopTo         *int   `json:"loop_to,omitempty"`
	Witness        string `json:"witness,omitempty"`
	// Warnings say why a property that holds may say little.
	Warnings     []string `json:"warnings,omitempty"`
	GointVersion string   `json:"goint_version,omitempty"`
	SpecSHA256   string   `json:"spec_sha256,omitempty"`
}

var simpleSelector = regexp.MustCompile(`^[a-zA-Z_][a-zA-Z_0-9]*$`)

// VerifyTemporal checks a temporal property in every state of the model. No
// verification receipt or claim tier is produced.
func (Goint) VerifyTemporal(ctx context.Context, opts TemporalOpts) (TemporalResult, error) {
	if opts.Main == "" {
		opts.Main = strings.TrimSuffix(filepath.Base(opts.Spec), ".qnt")
	}
	if opts.Init == "" {
		opts.Init = "init"
	}
	if opts.Step == "" {
		opts.Step = "step"
	}
	res := TemporalResult{TemporalOpts: opts, Status: "incomplete", GointVersion: GointVersion}
	for _, name := range []string{opts.Main, opts.Init, opts.Step, opts.Temporal} {
		if !simpleSelector.MatchString(name) {
			return res, fmt.Errorf("expected simple module, action and temporal identifiers, got %q", name)
		}
	}
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
	}
	spec, err := specPath(opts.Spec)
	if err != nil {
		return res, err
	}
	res.SpecSHA256, _, err = SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	m, err := load(ctx, goint.Spec{File: spec, Module: opts.Main, Init: opts.Init, Step: opts.Step, Temporal: one(opts.Temporal)})
	if err != nil {
		return res, err
	}
	if res.Formula, err = m.formula(opts.Temporal); err != nil {
		return res, err
	}
	found, err := m.check(ctx, goint.CheckOptions{})
	if err != nil {
		return res, err
	}
	after, _, err := SpecClosureSHA256(spec)
	if err != nil {
		return res, err
	}
	if after != res.SpecSHA256 {
		return res, errors.New("Quint model changed while checking temporal property")
	}
	return res, res.read(m, found)
}

// formula returns the text of a temporal definition.
func (m *model) formula(name string) (string, error) {
	i := slices.IndexFunc(m.outline.Definitions, func(d goint.Definition) bool { return d.Name == name })
	if i < 0 || m.outline.Definitions[i].Qualifier != "temporal" {
		return "", fmt.Errorf("expected a temporal definition of %s", name)
	}
	d := m.outline.Definitions[i]
	data, err := reader(m.file)(d.Pos.File)
	if err != nil {
		return "", err
	}
	if d.Pos.Offset < 0 || d.End > len(data) || d.Pos.Offset >= d.End {
		return "", errors.New("Quint model changed while checking temporal property")
	}
	_, body, ok := strings.Cut(string(data[d.Pos.Offset:d.End]), "=")
	if !ok {
		return "", fmt.Errorf("expected a temporal definition of %s", name)
	}
	return strings.TrimSpace(body), nil
}

// read takes only an answer about every state.
func (r *TemporalResult) read(m *model, found *goint.CheckResult) error {
	r.DistinctStates = found.States
	if len(found.Violations) > 0 {
		t := found.Violations[0].Trace
		// Without a loop it would be a violation of something else.
		if t == nil || t.Loop == nil || *t.Loop < 0 || *t.Loop >= len(t.States) {
			return errors.New("temporal violation without a loop witness")
		}
		text, err := m.behavior(t)
		if err != nil {
			return err
		}
		r.LoopTo, r.Witness, r.Status = t.Loop, text, "refuted"
		return nil
	}
	if !found.Complete || len(found.Undecided) > 0 {
		return fmt.Errorf("the temporal check did not finish. It visited %d states. Make the model smaller", found.States)
	}
	if found.Stuck {
		r.Warnings = append(r.Warnings, "no step is possible in any state, so only behaviors that stay in an initial state were checked")
	}
	if len(found.Unfair) > 0 {
		text, err := m.behavior(found.Unfair[0].Trace)
		if err != nil {
			return err
		}
		r.Warnings = append(r.Warnings, r.Temporal+" holds only because it assumes a fairness that is impossible after these steps:\n"+text)
	}
	r.Status = "no_violation"
	return nil
}

// behavior writes the states of a trace for people.
func (m *model) behavior(t *goint.Trace) (string, error) {
	data, err := m.itf("violation", t, true)
	if err != nil {
		return "", err
	}
	tr, err := itf.Parse(data)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	for i, s := range tr.States {
		fmt.Fprintf(&b, "State %d, after %s\n", i, s.Action)
		for _, name := range tr.Vars {
			if v, ok := s.Vars[name]; ok {
				fmt.Fprintf(&b, "  %s = %s\n", name, itf.Format(v))
			}
		}
	}
	if last := len(tr.States) - 1; t.Loop == nil {
	} else if *t.Loop == last {
		fmt.Fprintf(&b, "and then it stays in state %d forever", last)
	} else {
		fmt.Fprintf(&b, "and then it goes back to state %d, and repeats this forever", *t.Loop)
	}
	return strings.TrimSpace(b.String()), nil
}
