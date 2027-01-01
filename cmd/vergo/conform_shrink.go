package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
)

type shrinkOptions struct {
	enabled       bool
	budget        int
	admit, source string
}
type shrinkReport struct {
	Attempts int    `json:"attempts"`
	Artifact string `json:"artifact,omitempty"`
}

func (o *shrinkOptions) prepare(root string, a *conform.Artifact) error {
	if o.admit != "" {
		module := oracleReport{Path: o.admit}
		if err := module.load(root); err != nil {
			return err
		}
		o.source = module.source
		if a.AdmissionSHA256 == "" {
			a.AdmissionSHA256 = module.SHA256
		}
	}
	if a.AdmissionSHA256 != "" && (o.source == "" || digest([]byte(o.source)) != a.AdmissionSHA256) {
		return errors.New("shrinking requires -admit with the recorded admission digest")
	}
	ok, err := o.allowed(a, a.Records[0].Case)
	if err != nil {
		return err
	}
	if !ok {
		return errors.New("original case is outside the admitted domain")
	}
	return nil
}

func (o shrinkOptions) allowed(a *conform.Artifact, c conform.Case) (bool, error) {
	d := conform.Domain{Bounds: a.Bounds}
	if ok, err := d.Contains(a.Plan, c); err != nil || !ok || o.source == "" {
		return ok, err
	}
	rows, err := conform.Admission(context.Background(), o.source, []conform.Case{c})
	if err != nil {
		return false, err
	}
	return rows[0], nil
}

type failureKey struct {
	method, path string
	lean, native core.ExecutionStatus
}
type trial func(conform.Example) (failureKey, any, error)

// The original replay is the first witness. Require an independent repeat
// before searching, then repeat the winning candidate before publication.
func (r *replayReport) minimize(root string, pc plannedCheck, before conform.Evidence, opts shrinkOptions, x conform.Example, key failureKey, original any, run trial) error {
	r.Shrink = &shrinkReport{}
	check := func(c conform.Example, want any) error {
		k, data, err := run(c)
		if err != nil {
			return err
		}
		if k != key || !sameWire(data, want) {
			return errors.New("unstable failure, original artifact retained")
		}
		return nil
	}
	if err := check(x, original); err != nil {
		return err
	}
	var winner any
	result, n, err := conform.Minimize(x, opts.budget, func(candidate conform.Example) (bool, error) {
		k, data, err := run(candidate)
		if err != nil || k != key {
			return false, err
		}
		winner = data
		return true, nil
	})
	r.Shrink.Attempts = n
	if err != nil || winner == nil {
		return err
	}
	if err := check(result, winner); err != nil {
		return err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	if before != after {
		return errors.New("inputs changed during shrinking")
	}
	r.Shrink.Artifact, err = saveMismatch(root, winner)
	return err
}

func (r *replayReport) shrinkCall(root string, pc plannedCheck, before conform.Evidence, opts shrinkOptions, p *core.Program, a conform.Artifact) error {
	c := a.Records[0].Case
	key := func(cmp conform.Comparison) failureKey {
		if cmp.First == nil {
			return failureKey{}
		}
		return failureKey{a.Plan.Function, cmp.Path, cmp.First.Lean.Status, cmp.First.Go.Status}
	}
	return r.minimize(root, pc, before, opts, conform.Example{Initial: c.Inputs}, key(r.Recorded), a, func(x conform.Example) (failureKey, any, error) {
		c.Inputs = x.Initial
		if ok, err := opts.allowed(&a, c); err != nil || !ok {
			return failureKey{}, nil, err
		}
		cs := []conform.Case{c}
		ctx := context.Background()
		l, _, err := conform.RunLean(ctx, a.Plan, p, cs, sampleFuel)
		if err != nil {
			return failureKey{}, nil, err
		}
		g, err := conform.RunNative(ctx, root, a.Plan, p, cs)
		if err != nil {
			return failureKey{}, nil, err
		}
		cmp, err := a.Plan.Compare(cs, l, g)
		if err != nil || cmp.First == nil {
			return failureKey{}, nil, err
		}
		out := a
		out.Records = []conform.Record{*cmp.First}
		return key(cmp), out, nil
	})
}

func (r *replayReport) runMachine(root string, pc plannedCheck, data []byte, allow bool, opts shrinkOptions, before conform.Evidence) error {
	if opts.admit != "" {
		return errors.New("-admit is for single calls")
	}
	var a conform.TraceArtifact
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(&a); err != nil {
		return err
	}
	if d.Decode(new(any)) != io.EOF || a.Evidence.Generator < 1 {
		return errors.New("invalid machine artifact")
	}
	roots, err := core.LoadRootsFor(root, pc.target.Package, pc.target.Machine, pc.platform())
	if err != nil {
		return err
	}
	m, err := conform.NewMachine(pc.target, pc.check.Platform, roots)
	if err != nil {
		return err
	}
	x, err := m.ValidateFailure(a.TraceFailure)
	if err != nil {
		return err
	}
	r.Saved = a.Evidence
	if err := r.checkModel(m.ModelDigest(), allow); err != nil {
		return err
	}
	trace := a.Prefix[0].Trace
	key := func(s conform.TraceStep) failureKey {
		return failureKey{s.Action.Method, s.Path, s.Lean.Status, s.Go.Status}
	}
	run := func(x conform.Example) (failureKey, any, error) {
		var rows []conform.TraceStep
		record := func(s conform.TraceStep) error {
			s.Trace = trace
			s.Lean.ID = fmt.Sprintf("%d/%d", trace, s.Step)
			s.Go.ID = s.Lean.ID
			rows = append(rows, s)
			return nil
		}
		out, err := m.Run(context.Background(), root, x.TraceOptions(record))
		if err != nil {
			return failureKey{}, nil, err
		}
		if out.First != nil {
			record(*out.First)
			out.First = &rows[len(rows)-1]
		}
		if r.Trace == nil {
			r.Trace = &out
			for i, s := range rows {
				if sameWire(s, a.Prefix[i]) {
					r.Reproduced++
				}
			}
		}
		if out.First == nil {
			return failureKey{}, nil, nil
		}
		current := a
		current.TraceFailure = &conform.TraceFailure{Plans: a.Plans, Initial: x.Initial, Prefix: rows}
		return key(*out.First), current, nil
	}
	_, _, err = run(x)
	if err != nil {
		return err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	if after != before {
		return errors.New("build or contract changed during replay")
	}
	if !opts.enabled && r.witness == nil {
		return nil
	}
	if r.Reproduced != len(a.Prefix) {
		return errors.New("original trace did not reproduce")
	}
	if r.witness != nil {
		for _, s := range a.Prefix {
			// ValidateFailure checked each method and its pre-state against these roots.
			i := slices.Index(pc.target.Machine, s.Action.Method)
			c := conform.Case{Version: conform.Version, ID: s.Go.ID, Inputs: slices.Concat(s.Before, s.Action.Args)}
			r.witness.add(a.Plans[i], roots[i], conform.Record{Case: c, Lean: s.Lean, Go: s.Go})
		}
		return nil
	}
	return r.minimize(root, pc, before, opts, x, key(a.Prefix[len(a.Prefix)-1]), a, run)
}

// Compare serialized observations: nil and empty omitted result slices
// both represent absence, while an explicit false still occupies a slot.
func sameWire(a, b any) bool {
	x, err := json.Marshal(a)
	if err != nil {
		return false
	}
	y, err := json.Marshal(b)
	return err == nil && bytes.Equal(x, y)
}
