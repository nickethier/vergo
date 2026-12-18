package conform

import (
	"context"
	"crypto/sha256"
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// Domain describes a finite Cartesian product over the plan's flattened
// inputs. Guards change the order, never membership. A separate executable
// admission check can restrict the product without interpreting a Prop.
type Domain struct {
	Bounds    map[string]Bounds `json:"bounds"`
	Guards    []Guard           `json:"guards,omitempty"`
	Admission string            `json:"-"`
}

type Bounds struct {
	Min string `json:"min"`
	Max string `json:"max"`
}

type Guard struct {
	Left  string `json:"left"`
	Op    string `json:"op"`
	Right string `json:"right"`
}

type GuardHits struct {
	Guard
	Source string `json:"source"`
	True   int    `json:"true"`
	False  int    `json:"false"`
}

type DomainReport struct {
	Size            string      `json:"size"` // before filtering, possibly larger than uint64
	Limit           int         `json:"limit"`
	Truncated       bool        `json:"truncated"`
	Subset          bool        `json:"subset"`
	AdmissionSHA256 string      `json:"admission_sha256,omitempty"`
	Guards          []GuardHits `json:"guards"`
}

// rank gives bool and all integer widths an exact, monotonically ordered
// representation, including both neighbours of each 64-bit endpoint.
func rank(v string) *big.Int {
	switch v {
	case "false":
		return big.NewInt(0)
	case "true":
		return big.NewInt(1)
	}
	n, _ := new(big.Int).SetString(v, 10)
	return n
}

type axis struct {
	field  Field
	lo, hi *big.Int
}

func (a axis) value(n *big.Int) string {
	if a.field.Type == "bool" {
		return strconv.FormatBool(n.Sign() != 0)
	}
	return n.String()
}

func (d Domain) axes(p Plan) ([]axis, *big.Int, error) {
	if d.Bounds == nil || len(d.Bounds) != len(p.Inputs) {
		return nil, nil, fmt.Errorf("provide exactly one bound per input")
	}
	size := big.NewInt(1)
	var axes []axis
	for _, f := range p.Inputs {
		b, ok := d.Bounds[f.Path]
		if !ok {
			return nil, nil, fmt.Errorf("missing bound for %s", f.Path)
		}
		for _, v := range []string{b.Min, b.Max} {
			if err := validateValues([]Field{f}, []string{v}); err != nil {
				return nil, nil, err
			}
		}
		a := axis{f, rank(b.Min), rank(b.Max)}
		if a.lo.Cmp(a.hi) > 0 {
			return nil, nil, fmt.Errorf("reversed bounds for %s", f.Path)
		}
		width := new(big.Int).Sub(a.hi, a.lo)
		size.Mul(size, width.Add(width, big.NewInt(1)))
		axes = append(axes, a)
	}
	return axes, size, nil
}

// GenerateDomain spends the sample budget on distinct candidates. Finishing
// the product early is a complete enumeration. An empty admission set cannot
// support a successful comparison.
func GenerateDomain(ctx context.Context, p Plan, root *core.Program, d Domain, limit int) (Batch, DomainReport, error) {
	b := Batch{Discarded: map[string]int{}}
	report := DomainReport{Limit: limit, Subset: true}
	if limit <= 0 {
		return b, report, fmt.Errorf("expected positive domain limit")
	}
	if err := p.ValidateProgram(root); err != nil {
		return b, report, err
	}
	axes, size, err := d.axes(p)
	if err != nil {
		return b, report, err
	}
	report.Size = size.String()
	report.Truncated = size.Cmp(big.NewInt(int64(limit))) > 0
	guards, err := compileGuards(root, axes, d.Guards)
	if err != nil {
		return b, report, err
	}
	cases := enumerate(axes, guards, limit)
	b.Attempts = len(cases)
	if d.Admission != "" {
		report.AdmissionSHA256 = fmt.Sprintf("%x", sha256.Sum256([]byte(d.Admission)))
		rows, err := Admission(ctx, d.Admission, cases)
		if err != nil {
			return b, report, fmt.Errorf("Lean admission: %w", err)
		}
		for i, ok := range rows {
			if ok {
				b.Cases = append(b.Cases, cases[i])
			} else {
				b.Discarded["admission"]++
			}
		}
	} else {
		b.Cases = cases
	}
	// Cases are unique, so cardinality detects full representable coverage
	// independently of any proposition in the contract.
	var bits uint
	for _, a := range axes {
		bits += uint(a.field.Bits)
	}
	report.Subset = new(big.Int).Lsh(big.NewInt(1), bits).Cmp(big.NewInt(int64(len(b.Cases)))) != 0
	for _, g := range guards {
		h := GuardHits{Guard: g.Guard, Source: g.source}
		for _, c := range b.Cases {
			if g.test(c.Inputs) {
				h.True++
			} else {
				h.False++
			}
		}
		report.Guards = append(report.Guards, h)
	}
	if len(b.Cases) == 0 {
		return b, report, fmt.Errorf("%w: no admitted inputs in %d attempts", ErrAttempts, b.Attempts)
	}
	return b, report, nil
}

// Prioritize equality and adjacent points, then resume lexicographic
// enumeration. Only the directed prefix needs duplicate tracking.
func enumerate(axes []axis, guards []comparison, limit int) []Case {
	var cases []Case
	seen := map[string]bool{}
	add := func(row []string, directed bool) {
		key := strings.Join(row, ",")
		if seen[key] {
			return
		}
		if directed {
			seen[key] = true
		}
		cases = append(cases, Case{Version: Version, ID: strconv.Itoa(len(cases) + 1), Inputs: slices.Clone(row)})
	}
	row := make([]string, len(axes))
	for i, a := range axes {
		row[i] = a.value(a.lo)
	}
	for _, g := range guards {
		left := axes[g.left]
		pivot := g.constant
		sample := slices.Clone(row)
		if g.right >= 0 {
			if g.left == g.right {
				continue
			}
			other := axes[g.right]
			pivot = other.lo
			if pivot.Cmp(left.lo) < 0 {
				pivot = left.lo
			}
			if pivot.Cmp(other.hi) > 0 {
				pivot = other.hi
			}
			sample[g.right] = other.value(pivot)
		}
		for _, delta := range []int64{0, -1, 1} {
			v := new(big.Int).Add(pivot, big.NewInt(delta))
			if v.Cmp(left.lo) < 0 || v.Cmp(left.hi) > 0 {
				continue
			}
			sample[g.left] = left.value(v)
			add(sample, true)
			if len(cases) == limit {
				return cases
			}
		}
	}
	for len(cases) < limit {
		add(row, false)
		i := len(row) - 1
		for ; i >= 0; i-- {
			a := axes[i]
			v := rank(row[i])
			if v.Cmp(a.hi) < 0 {
				row[i] = a.value(v.Add(v, big.NewInt(1)))
				break
			}
			row[i] = a.value(a.lo)
		}
		if i < 0 {
			break
		}
	}
	return cases
}
