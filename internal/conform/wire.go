package conform

import (
	"encoding/json"
	"fmt"
	"io"
	"reflect"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

// Case is the entire request sent to a runner. All leaves are canonical
// decimal or boolean strings in plan order, including full-width uint64.
type Case struct {
	Version int      `json:"version"`
	ID      string   `json:"id"`
	Inputs  []string `json:"inputs"`
}

type Observation struct {
	Version   int                  `json:"version"`
	ID        string               `json:"id"`
	Status    core.ExecutionStatus `json:"status"`
	Results   []string             `json:"results,omitempty"`
	PostState []string             `json:"postState,omitempty"`
	Fault     string               `json:"fault,omitempty"`
}

func (p Plan) ValidateCase(c Case) error {
	if c.Version != Version || c.ID == "" {
		return fmt.Errorf("invalid case identity or version")
	}
	return validateValues(p.Inputs, c.Inputs)
}

func (p Plan) ValidateCases(cs []Case) error {
	seen := map[string]bool{}
	for _, c := range cs {
		if err := p.ValidateCase(c); err != nil {
			return fmt.Errorf("case %q: %w", c.ID, err)
		}
		if seen[c.ID] {
			return fmt.Errorf("duplicate case %q", c.ID)
		}
		seen[c.ID] = true
	}
	return nil
}

func (p Plan) ValidateObservation(o Observation) error {
	if o.Version != Version || o.ID == "" {
		return fmt.Errorf("invalid observation identity or version")
	}
	switch o.Status {
	case core.Returned:
		if o.Fault != "" {
			return fmt.Errorf("unexpected fault on return")
		}
		if err := validateValues(p.Results, o.Results); err != nil {
			return err
		}
		return validateValues(p.PostState, o.PostState)
	case core.Panicked, core.Exhausted, core.Rejected:
		if len(o.Results) > 0 {
			return fmt.Errorf("unexpected results on failure")
		}
		if len(o.PostState) > 0 {
			if o.Status != core.Panicked {
				return fmt.Errorf("unexpected state on incomplete execution")
			}
			return validateValues(p.PostState, o.PostState)
		}
		return nil
	default:
		return fmt.Errorf("unknown execution status %d", o.Status)
	}
}

// Evidence identifies a run independently of how its cases were generated.
type Evidence struct {
	Build     string `json:"build"`
	Model     string `json:"model"`
	Contract  string `json:"contract"`
	Generator int    `json:"generator"`
	Seed      uint64 `json:"seed,string"`
}

type Record struct {
	Case Case        `json:"case"`
	Lean Observation `json:"lean"`
	Go   Observation `json:"go"`
}

type Artifact struct {
	Bounds          map[string]Bounds `json:"bounds,omitempty"`
	AdmissionSHA256 string            `json:"admission_sha256,omitempty"`
	Version         int               `json:"version"`
	Plan            Plan              `json:"plan"`
	Evidence        Evidence          `json:"evidence"`
	Records         []Record          `json:"records"`
}

// Decode checks the saved schema against a freshly resolved plan. Comparing
// evidence digests for drift is a separate replay policy decision.
func (p Plan) Decode(r io.Reader) (Artifact, error) {
	d := json.NewDecoder(r)
	d.DisallowUnknownFields()
	var a Artifact
	if err := d.Decode(&a); err != nil {
		return Artifact{}, err
	}
	if d.Decode(new(any)) != io.EOF {
		return Artifact{}, fmt.Errorf("trailing replay data")
	}
	if a.Version != Version || !reflect.DeepEqual(a.Plan, p) || len(a.Records) == 0 {
		return Artifact{}, fmt.Errorf("incompatible or empty replay")
	}
	e := a.Evidence
	if e.Build == "" || e.Model == "" || e.Contract == "" || e.Generator < 1 {
		return Artifact{}, fmt.Errorf("missing provenance")
	}
	cases := make([]Case, len(a.Records))
	for i, r := range a.Records {
		cases[i] = r.Case
		for _, o := range []Observation{r.Lean, r.Go} {
			if o.ID != r.Case.ID {
				return Artifact{}, fmt.Errorf("observation ID does not match case %q", r.Case.ID)
			}
			if err := p.ValidateObservation(o); err != nil {
				return Artifact{}, fmt.Errorf("case %q: %w", o.ID, err)
			}
		}
	}
	if err := p.ValidateCases(cases); err != nil {
		return Artifact{}, err
	}
	return a, nil
}

// ValidateProgram prevents using a stale wire layout with a different ABI.
// The caller separately tracks source and model identity for replay.
func (p Plan) ValidateProgram(root *core.Program) error {
	current, err := NewPlan(manifest.Target{Name: p.Target, Package: p.Package, Func: p.Function}, p.Platform, root)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(current, p) {
		return fmt.Errorf("conformance plan does not match program signature")
	}
	return nil
}
