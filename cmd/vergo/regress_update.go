package main

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

// updateRegressions computes saved cases again after a change of the model. A
// case keeps its actions and inputs, and gets the states of the current model.
// Nothing is written unless the model still allows every case, and the code
// passes it.
func updateRegressions(root string, cfg manifest.Target, test, testDir string, r conformance.ReplayResult) (any, string, error) {
	if r.Campaign == nil || r.Campaign.Spec == "" {
		return nil, "", errors.New("the selected test has no Spec to compute the steps with")
	}
	p := plannedCheck{testDir: testDir}
	dir, err := p.moduleRelativeSpec(root, r.RegressionsDir)
	if err != nil {
		return nil, "", err
	}
	base, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer base.Close()
	paths, err := regressionFiles(base, dir)
	if err != nil {
		return nil, "", err
	}
	runner, err := quint.Resolve()
	if err != nil {
		return nil, "", err
	}
	spec := r.Campaign.Spec
	if !filepath.IsAbs(spec) {
		spec = filepath.Join(testDir, spec)
	}

	type change struct {
		old, name string
		data      []byte
	}
	var changes []change
	report := regressionReport{Target: cfg.Name, Test: test, Cases: []regressionEntry{}}
	snapshot, taken := map[string]string{}, map[string]string{}
	var human strings.Builder
	for _, path := range paths {
		data, err := readSavedCase(base, path)
		if err != nil {
			return nil, "", err
		}
		snapshot[path] = digest(data)
		tr, err := itf.Parse(data)
		if err != nil {
			return nil, "", fmt.Errorf("%s: %w", path, err)
		}
		status, binding := "unchanged", true
		saved, err := conformance.CheckBinding(tr, r)
		if errors.As(err, new(*conformance.StaleTrace)) {
			status = "updated"
			if data, tr, err = recompute(runner, spec, r, tr); err == nil {
				data, err = conformance.BindTrace(data, r)
			}
			if err != nil {
				return nil, "", fmt.Errorf("%s: %w", path, err)
			}
			if _, msg, err := replaySelected(root, cfg, test, path, data, 0); err != nil {
				return nil, "", fmt.Errorf("%s, with the states of the current model: %s: %w", path, msg, err)
			}
		} else if err != nil {
			return nil, "", fmt.Errorf("%s: %w", path, err)
		} else {
			binding = saved != nil
		}
		sum := tr.ExecutionSHA256()
		if first := taken[sum]; first != "" {
			return nil, "", fmt.Errorf("%s and %s now have the same steps. Delete one of them", first, path)
		}
		taken[sum] = path
		name := path
		if status == "updated" {
			name = filepath.Join(dir, "case-"+sum+".itf.json")
			changes = append(changes, change{path, name, data})
		}
		report.Cases = append(report.Cases, regressionEntry{name, digest(data), sum, status, len(tr.States) - 1, binding})
		fmt.Fprintf(&human, "%s %s (%s)\n", status, filepath.ToSlash(path), plural(len(tr.States)-1, "step"))
	}
	if err := checkSnapshot(base, []string{dir}, snapshot); err != nil {
		return nil, "", err
	}
	out, err := openRegressionDir(base, dir)
	if err != nil {
		return nil, "", err
	}
	defer out.Close()
	for _, c := range changes {
		file, old := filepath.Base(c.name), filepath.Base(c.old)
		if file == old {
			// The name is made from the steps and states, and those are the same.
			if err := out.WriteFile(file, c.data, 0o600); err != nil {
				return nil, "", err
			}
			continue
		}
		f, err := out.OpenFile(file, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0o600)
		if err != nil {
			return nil, "", err
		}
		_, err = f.Write(c.data)
		if err := errors.Join(err, f.Close()); err != nil {
			return nil, "", errors.Join(err, out.Remove(file))
		}
		if err := out.Remove(old); err != nil {
			return nil, "", err
		}
	}
	if len(changes) == 0 {
		human.WriteString("Every saved case already belongs to the current model.\n")
	} else {
		fmt.Fprintf(&human, "The updated cases have the same actions and inputs as before, and the code passes them. Run vergo verify %s.\n", cfg.Name)
	}
	return report, human.String(), nil
}

// recompute finds a run of the model with the actions and inputs of tr.
func recompute(runner *quint.Runner, spec string, r conformance.ReplayResult, tr *itf.Trace) ([]byte, *itf.Trace, error) {
	const samples = 400
	tmp, err := os.MkdirTemp("", "vergo-regress-")
	if err != nil {
		return nil, nil, err
	}
	defer os.RemoveAll(tmp)
	opts := quint.ReplanOpts{Spec: spec, Main: r.Module, Invariant: r.Invariant, OutDir: tmp, Samples: samples, Seed: "1"}
	var plan []int
	for i, st := range tr.States[1:] {
		picks := map[string]any{}
		for _, name := range st.Picks.Keys() {
			picks[name], _ = st.Picks.Raw(name)
		}
		opts.Steps = append(opts.Steps, quint.PlannedStep{Action: st.Action, Picks: picks})
		plan = append(plan, i)
	}
	opts.Plans = [][]int{plan}
	ctx, cancel := context.WithTimeout(context.Background(), multiEngineTimeout)
	defer cancel()
	gen, err := runner.Replan(ctx, opts)
	if err != nil {
		return nil, nil, err
	}
	for _, sameStart := range []bool{true, false} {
		for _, name := range gen.TraceFiles {
			data, err := os.ReadFile(name)
			if err != nil {
				return nil, nil, err
			}
			got, err := itf.Parse(data)
			if err != nil {
				return nil, nil, err
			}
			if sameInputs(tr, got) && (!sameStart || sameValues(tr.States[0].Vars, got.States[0].Vars)) {
				return data, got, nil
			}
		}
	}
	return nil, nil, errors.New("the model no longer allows these steps with these inputs. If that is what you want, delete the file")
}

func sameInputs(want, got *itf.Trace) bool {
	if len(want.States) != len(got.States) {
		return false
	}
	for i := range want.States[1:] {
		a, b := want.States[i+1], got.States[i+1]
		if a.Action != b.Action {
			return false
		}
		for _, name := range a.Picks.Keys() {
			x, _ := a.Picks.Raw(name)
			// The model can have lost an input, but not changed its value.
			if y, ok := b.Picks.Raw(name); ok && itf.Format(x) != itf.Format(y) {
				return false
			}
		}
	}
	return true
}

func sameValues(want, got map[string]any) bool {
	for name, x := range want {
		if y, ok := got[name]; ok && itf.Format(x) != itf.Format(y) {
			return false
		}
	}
	return true
}

// staleAdvice says how to go on with saved cases after a change of the model.
func staleAdvice(target, test string) string {
	return fmt.Sprintf("After a change of the model, run vergo regress update -target %s -test %s. It computes the same steps again with the current model.", target, test)
}
