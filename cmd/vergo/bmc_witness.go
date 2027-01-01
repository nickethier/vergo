package main

import (
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/shared/conformance"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// A witness is existential evidence at the safety bound. Step zero is a
// real result, distinct from a search that did not reach its goal.
type boundedObservation struct {
	Name       string `json:"name"`
	Backend    string `json:"backend"`
	MaxSteps   int    `json:"max_steps"`
	Reached    bool   `json:"reached"`
	Step       *int   `json:"step,omitempty"`
	ITF        string `json:"itf,omitempty"`
	SHA256     string `json:"itf_sha256,omitempty"`
	DurationMS int64  `json:"duration_ms"`
}

func witnessPath(sum string) string {
	return receiptDirectory + "/witness-" + sum + ".itf.json"
}

// Use only content-derived names. Publish a complete private file before
// storing its reference. Concurrent successful checks can share identical ITF.
func saveWitness(root string, data []byte) (string, string, error) {
	dir, err := openReceipts(root, true)
	if err != nil {
		return "", "", err
	}
	defer dir.Close()
	tmp := ".witness-" + rand.Text()
	f, err := dir.OpenFile(tmp, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return "", "", err
	}
	defer dir.Remove(tmp)
	_, err = f.Write(data)
	if err = errors.Join(err, f.Close()); err != nil {
		return "", "", err
	}
	sum := digest(data)
	name := witnessPath(sum)
	return name, sum, dir.Rename(tmp, filepath.Base(name))
}

func (p *plannedCheck) searchWitnesses(ctx context.Context, r quint.BoundedChecker, backend, root string, opts quint.BMCOpts, goals []string, rep *quintReport) error {
	for _, name := range goals {
		// The matrix recheck also covers changes after the final search.
		sum, _, err := specClosureFiles(root, p.target.Spec)
		if err != nil {
			return err
		}
		if sum != rep.SpecSHA256 {
			return errors.New("Quint closure changed between safety and witness checks")
		}
		result, err := r.CheckBMCObservation(ctx, opts, name)
		if err != nil {
			return fmt.Errorf("target %s bounded observation %s: %w", p.target.Name, name, err)
		}
		w := boundedObservation{Name: name, Backend: backend, MaxSteps: opts.MaxSteps, Reached: result.Reached, DurationMS: result.Duration.Milliseconds()}
		if result.Reached {
			w.Step = &result.Step
			w.ITF, w.SHA256, err = saveWitness(root, result.ITF)
			if err != nil {
				return fmt.Errorf("save bounded observation %s: %w", name, err)
			}
			p.check.Inputs.Files[w.ITF] = w.SHA256
		}
		rep.BMCObservations = append(rep.BMCObservations, w)
	}
	return nil
}

// Bind goal order, depths and selectors to the actual witness bytes. The
// verifier binary, Quint and goint versions, target declaration and spec closure are
// independently fingerprinted in the enclosing verification inputs.
func witnessDigest(rows []boundedObservation) string {
	if len(rows) == 0 {
		return ""
	}
	data, _ := json.Marshal(rows)
	return digest(data)
}

// Re-read witness files without executing Quint or following receipt paths
// supplied by a report. A missing or edited file changes the input set.
func collectWitnesses(root string, in *verificationInputs, report json.RawMessage) {
	var rep quintReport
	if conformance.DecodeGenerated(report, &rep) != nil || len(rep.BMCObservations) == 0 {
		return
	}
	in.ArtifactsSHA256 = witnessDigest(rep.BMCObservations)
	dir, err := openReceipts(root, false)
	if err != nil {
		return
	}
	defer dir.Close()
	for _, w := range rep.BMCObservations {
		if _, err := readWitness(dir, w); err == nil {
			in.Files[w.ITF] = w.SHA256
		}
	}
}

func readWitness(dir *os.Root, w boundedObservation) ([]byte, error) {
	if !w.Reached || w.Step == nil || !sha256Pattern.MatchString(w.SHA256) || w.ITF != witnessPath(w.SHA256) {
		return nil, errors.New("invalid witness reference")
	}
	name := filepath.Base(w.ITF)
	info, err := dir.Lstat(name)
	if err != nil || !info.Mode().IsRegular() || info.Size() > quint.MaxWitnessBytes {
		return nil, errors.New("missing or invalid witness file")
	}
	data, err := dir.ReadFile(name)
	if err != nil || digest(data) != w.SHA256 {
		return nil, errors.New("witness digest mismatch")
	}
	var step int
	switch w.Backend {
	case quint.BackendGoint:
		step, err = quint.ValidateGointWitness(data, w.MaxSteps)
	case quint.BackendApalache:
		step, err = quint.ValidateWitnessITF(data, nil, w.MaxSteps)
	default:
		err = errors.New("unknown witness backend")
	}
	if err != nil {
		return nil, err
	}
	if step != *w.Step {
		return nil, errors.New("witness step mismatch")
	}
	return data, nil
}

type witnessDiff struct {
	Goal    string          `json:"goal"`
	Step    int             `json:"step"`
	Changes []itf.FieldDiff `json:"changes"`
}

// Recheck the bytes being displayed, even after status validated the receipt.
func explainWitnesses(root string, rows []boundedObservation) ([]witnessDiff, error) {
	dir, err := openReceipts(root, false)
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	var result []witnessDiff
	for _, w := range rows {
		data, err := readWitness(dir, w)
		if err != nil {
			return nil, err
		}
		tr, err := itf.Parse(data)
		if err != nil {
			return nil, err
		}
		changes, err := itf.DiffState(tr.States[0].Vars, tr.States[*w.Step].Vars, nil)
		if err != nil {
			return nil, err
		}
		result = append(result, witnessDiff{w.Name, *w.Step, changes})
	}
	return result, nil
}

func validWitnesses(t quintPlan, in *verificationInputs, rows []boundedObservation) bool {
	if len(rows) != len(t.BMCObservations) || witnessDigest(rows) != in.ArtifactsSHA256 {
		return false
	}
	for i, w := range rows {
		if w.Name != t.BMCObservations[i] || w.Backend != t.BMCBackend || w.MaxSteps != t.BMCMaxSteps || !w.Reached ||
			w.Step == nil || *w.Step < 0 || *w.Step > w.MaxSteps || w.DurationMS < 0 || !sha256Pattern.MatchString(w.SHA256) ||
			w.ITF != witnessPath(w.SHA256) || in.Files[w.ITF] != w.SHA256 {
			return false
		}
	}
	return true
}

func writeWitnesses(out *strings.Builder, c verificationCheck) {
	var rep quintReport
	if c.Freshness != "fresh" || conformance.DecodeGenerated(c.Report, &rep) != nil || len(rep.BMCObservations) == 0 {
		return
	}
	fmt.Fprintf(out, "  spec_sha256=%s\n", rep.SpecSHA256)
	if sim := rep.Simulation; sim != nil {
		fmt.Fprintf(out, "  simulation seed=%q samples=%d max_steps=%d\n", sim.Seed, sim.Samples, sim.MaxSteps)
		for _, o := range rep.Observations {
			fmt.Fprintf(out, "    simulation observation %s reached=%t\n", o.Name, o.Reached)
		}
	}
	if rep.BMC != nil {
		fmt.Fprintf(out, "  safety %s backend=%s max_steps=%d\n", rep.BMC.Status, rep.BMC.Backend, rep.BMC.MaxSteps)
	}
	for _, w := range rep.BMCObservations {
		fmt.Fprintf(out, "  bounded observation %s max_steps=%d", w.Name, w.MaxSteps)
		if w.Reached && w.Step != nil {
			fmt.Fprintf(out, " reached at step %d (%s)\n", *w.Step, w.ITF)
		} else {
			out.WriteString(" not reached\n")
		}
	}
}
