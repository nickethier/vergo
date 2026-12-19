package main

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"reflect"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
)

func loadHeapCases(root, path string) ([]conform.HeapCase, error) {
	if !filepath.IsLocal(path) {
		return nil, errors.New("-heap requires a module-relative path")
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	st, err := dir.Stat(path)
	if err != nil {
		return nil, err
	}
	if !st.Mode().IsRegular() {
		return nil, errors.New("-heap requires a regular file")
	}
	b, err := dir.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return conform.DecodeHeapCases(b)
}

// Both sampling and replay reconstruct the plan and execution context from
// the selected manifest entry. Serialized metadata never chooses a runner.
func executeHeap(root string, pc plannedCheck, cases []conform.HeapCase, saved *conform.HeapArtifact) (conform.HeapArtifact, error) {
	a := conform.HeapArtifact{Kind: "heap", Version: conform.Version}
	t := pc.target
	if !isLeanEngine(t.Engine) || t.Profile != "auto" || len(t.Machine) > 0 {
		return a, errors.New("heap cases require a single auto Lean function")
	}
	before, err := sampleEvidence(root, pc)
	a.Evidence = before
	a.Evidence.Generator = conform.Version
	if err != nil {
		return a, err
	}
	p, err := core.Load(root, t.Package, t.Func)
	if err != nil {
		return a, err
	}
	a.Plan, err = conform.NewHeapPlan(t, pc.check.Platform, p)
	if err != nil {
		return a, err
	}
	if saved != nil {
		if saved.Evidence.Generator != a.Evidence.Generator || saved.Evidence.Seed != 0 {
			return a, errors.New("invalid explicit heap provenance")
		}
		if !reflect.DeepEqual(a.Plan, saved.Plan) {
			return a, errors.New("incompatible heap plan")
		}
		if err := saved.Validate(p); err != nil {
			return a, err
		}
		if before.Build != saved.Evidence.Build || before.Contract != saved.Evidence.Contract {
			return a, errors.New("changed heap build or contract")
		}
	}
	a.Records, a.Evidence.Model, err = conform.RunHeap(context.Background(), root, a.Plan, p, cases, func(model string) error {
		if saved != nil && model != saved.Evidence.Model {
			return errors.New("changed heap model")
		}
		return nil
	})
	if err != nil {
		return a, err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return a, err
	}
	if before != after {
		return a, errors.New("build or contract changed during heap execution")
	}
	return a, nil
}

func sampleHeap(root string, pc plannedCheck, cases []conform.HeapCase, r *sampleReport) error {
	r.Attempts = len(cases)
	a, err := executeHeap(root, pc, cases, nil)
	r.Evidence = a.Evidence
	if err != nil {
		return err
	}
	for i, row := range a.Records {
		r.Compared++
		if !row.Match() {
			r.Mismatched++
			if r.HeapFirst == nil {
				r.HeapFirst = &a.Records[i]
			}
		}
	}
	r.Artifact, err = saveArtifact(root, "heap-", a)
	return err
}

func (r *replayReport) runHeap(root string, pc plannedCheck, saved conform.HeapArtifact) error {
	r.Saved = saved.Evidence
	cases := make([]conform.HeapCase, len(saved.Records))
	for i, row := range saved.Records {
		cases[i] = row.Case
	}
	a, err := executeHeap(root, pc, cases, &saved)
	r.Build, r.Contract, r.Model = a.Evidence.Build, a.Evidence.Contract, a.Evidence.Model
	if err != nil {
		return err
	}
	for i, row := range a.Records {
		prior := saved.Records[i]
		r.Recorded.Compared++
		if !prior.Match() {
			r.Recorded.Mismatched++
		}
		r.Current.Compared++
		if !row.Match() {
			r.Current.Mismatched++
			if r.HeapFirst == nil {
				r.HeapFirst = &a.Records[i]
			}
		}
		if sameWire(prior, row) {
			r.Reproduced++
		}
		prior.Go = row.Go
		r.Historical.Compared++
		if !prior.Match() {
			r.Historical.Mismatched++
		}
	}
	return nil
}
