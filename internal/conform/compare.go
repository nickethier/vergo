package conform

import (
	"fmt"

	"github.com/nickethier/vergo/internal/core"
)

type Comparison struct {
	Compared        int     `json:"compared"`
	Mismatched      int     `json:"mismatched"`
	Rejected        int     `json:"rejected"`
	Exhausted       int     `json:"exhausted"`
	PanicStatusOnly int     `json:"panic_status_only"`
	First           *Record `json:"first,omitempty"`
	Path            string  `json:"path,omitempty"`
}

// Compare validates both batches before reporting any agreement. The first
// discrepancy follows input order even when a runner reorders its responses.
func (p Plan) Compare(cases []Case, lean, native []Observation) (Comparison, error) {
	var c Comparison
	rows, err := p.join(cases, lean, native)
	if err != nil {
		return c, err
	}
	for _, x := range cases {
		r := rows[x.ID]
		a, b := r.Lean, r.Go
		switch {
		case a.Status == core.Rejected || b.Status == core.Rejected:
			c.Rejected++
			continue
		case a.Status == core.Exhausted || b.Status == core.Exhausted:
			c.Exhausted++
			continue
		}
		c.Compared++
		path := ""
		switch {
		case a.Status != b.Status:
			path = "status"
		case a.Status == core.Panicked && a.Fault != "" && a.Fault != b.Fault:
			path = "fault"
		case a.Status == core.Panicked && a.Fault == "":
			c.PanicStatusOnly++
		}
		if path == "" {
			path = firstDifference(p.Results, a.Results, b.Results)
		}
		// A bare Lean panic makes no assertion about state after the fault.
		if path == "" && len(a.PostState) > 0 {
			path = firstDifference(p.PostState, a.PostState, b.PostState)
		}
		if path != "" {
			c.Mismatched++
			if c.First == nil {
				c.First = r
				c.Path = path
			}
		}
	}
	return c, nil
}

func firstDifference(fields []Field, a, b []string) string {
	for i, v := range a {
		if i >= len(b) || v != b[i] {
			return fields[i].Path
		}
	}
	return ""
}

func (p Plan) join(cases []Case, lean, native []Observation) (map[string]*Record, error) {
	if len(cases) == 0 {
		return nil, fmt.Errorf("no cases to compare")
	}
	if err := p.ValidateCases(cases); err != nil {
		return nil, err
	}
	rows := make(map[string]*Record, len(cases))
	for _, x := range cases {
		rows[x.ID] = &Record{Case: x}
	}
	for i, batch := range [][]Observation{lean, native} {
		name := [2]string{"Lean", "Go"}[i]
		for _, o := range batch {
			r := rows[o.ID]
			if r == nil {
				return nil, fmt.Errorf("%s: unexpected ID %q", name, o.ID)
			}
			if err := p.ValidateObservation(o); err != nil {
				return nil, fmt.Errorf("%s %q: %w", name, o.ID, err)
			}
			dst := &r.Lean
			if i == 1 {
				dst = &r.Go
			}
			if dst.ID != "" {
				return nil, fmt.Errorf("%s: duplicate ID %q", name, o.ID)
			}
			*dst = o
		}
		if len(batch) != len(cases) {
			return nil, fmt.Errorf("%s: missing observations (%d of %d)", name, len(batch), len(cases))
		}
	}
	return rows, nil
}
