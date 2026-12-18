package conform

import (
	"context"
	"fmt"
	"math"
	"slices"

	"github.com/nickethier/vergo/internal/core"
)

// GenerateAdmitted preserves the generator's stream and case IDs. Ask Lean
// about a bounded batch before either runner sees the inputs. Only the
// consumed prefix counts toward attempts, even if more decisions are ready.
func GenerateAdmitted(ctx context.Context, plan Plan, opts GenerateOptions, src string) (Batch, error) {
	if opts.Admit != nil {
		return Batch{}, fmt.Errorf("cannot combine admission callbacks and a Lean oracle")
	}
	limit := opts.MaxAttempts
	if limit == 0 {
		if opts.Samples < 1 || opts.Samples > math.MaxInt/10 {
			return Batch{}, fmt.Errorf("invalid admission sample count")
		}
		limit = 10 * opts.Samples
	}
	candidates, err := Generate(plan, GenerateOptions{Seed: opts.Seed, Samples: limit, MaxAttempts: limit})
	if err != nil {
		return Batch{}, err
	}
	allowed, err := Admission(ctx, src, candidates.Cases)
	if err != nil {
		return Batch{}, fmt.Errorf("oracle admission: %w", err)
	}
	// Reuse the ordinary generator's attempt accounting and discard policy.
	i := 0
	opts.Admit = func(c Case) (string, error) {
		if i >= len(allowed) || c.ID != candidates.Cases[i].ID || !slices.Equal(c.Inputs, candidates.Cases[i].Inputs) {
			return "", fmt.Errorf("admission inputs changed")
		}
		i++
		if !allowed[i-1] {
			return "oracle", nil
		}
		return "", nil
	}
	return Generate(plan, opts)
}

// OracleResult is independent of the exact differential comparison. A shared
// failure can occur even when every observed leaf agrees.
type OracleResult struct {
	Checked          int     `json:"checked"`
	LeanViolations   int     `json:"lean_violations"`
	GoViolations     int     `json:"go_violations"`
	SharedViolations int     `json:"shared_violations"`
	First            *Record `json:"first,omitempty"`
	FirstBackend     string  `json:"first_backend,omitempty"`
}

func (o OracleResult) Failed() bool { return o.LeanViolations != 0 || o.GoViolations != 0 }

// CheckOracle evaluates one independent relation twice per admitted,
// comparable case. Both runners use the same observation projection. Bare
// panics expose no details because the Lean model erases the payload.
func (p Plan) CheckOracle(ctx context.Context, src string, cases []Case, lean, native []Observation) (OracleResult, error) {
	var result OracleResult
	records, err := p.join(cases, lean, native)
	if err != nil {
		return result, err
	}
	var rows []Case
	var checked []*Record
	for _, c := range cases {
		r := records[c.ID]
		if !observable(r.Lean.Status) || !observable(r.Go.Status) {
			continue
		}
		checked = append(checked, r)
		for _, o := range []Observation{r.Lean, r.Go} {
			inputs := make([]string, 0, 1+len(c.Inputs)+len(o.Results)+len(o.PostState))
			if o.Status == core.Panicked {
				inputs = append(inputs, "panic")
				inputs = append(inputs, c.Inputs...)
			} else {
				inputs = append(inputs, "returned")
				inputs = append(inputs, c.Inputs...)
				inputs = append(inputs, o.Results...)
				inputs = append(inputs, o.PostState...)
			}
			rows = append(rows, Case{Version: Version, ID: fmt.Sprint(len(rows)), Inputs: inputs})
		}
	}
	if len(rows) == 0 {
		return result, nil
	}
	// The batch protocol is flat. Only lengths from the trusted plan enter
	// generated Lean syntax. A panic has no projected results or state.
	expression := fmt.Sprintf("accepts (xs.tail.take %d) (xs.headD \"\") ((xs.drop %d).take %d) (xs.drop %d)", len(p.Inputs), 1+len(p.Inputs), len(p.Results), 1+len(p.Inputs)+len(p.Results))
	allowed, err := leanPredicate(ctx, src, expression, rows)
	if err != nil {
		return result, fmt.Errorf("oracle projection: %w", err)
	}
	for i, r := range checked {
		result.Checked++
		l, g := allowed[i*2], allowed[i*2+1]
		if !l {
			result.LeanViolations++
		}
		if !g {
			result.GoViolations++
		}
		if !l && !g {
			result.SharedViolations++
		}
		if (!l || !g) && result.First == nil {
			result.First = r
			switch {
			case l:
				result.FirstBackend = "go"
			case g:
				result.FirstBackend = "lean"
			default:
				result.FirstBackend = "both"
			}
		}
	}
	return result, nil
}

func observable(s core.ExecutionStatus) bool { return s == core.Returned || s == core.Panicked }
