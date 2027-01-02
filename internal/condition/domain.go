package condition

import (
	"slices"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// domainReport searches the conjunction of Requires independently of any
// implementation proof. A negative search over sampled words is inconclusive.
func domainReport(d mc.Declaration) DomainReport {
	report := DomainReport{Target: d.Target, Status: mc.Unknown}
	if len(d.Clauses) > logic.MaxItems {
		return report
	}
	var predicates []*logic.Obligation
	var inputs []logic.Sort
	var used []bool
	var width uint8
	words := []uint64{0, 1, ^uint64(0)}
	// Bound both Spec copies and all Eval work, including input checks.
	const maxWork = 1 << 20
	cost := 0
	contradiction := false
	for _, c := range d.Clauses {
		if c.Kind != mc.Requires {
			continue
		}
		if c.Predicate == nil {
			return report
		}
		s := c.Predicate.Spec()
		cost += len(s.Inputs) + len(s.Nodes)
		if cost > maxWork || len(s.Nodes) == 0 || len(s.Assumptions)+len(s.Dependencies) != 0 {
			return report
		}
		if len(predicates) == 0 {
			inputs, width = s.Inputs, s.Width
			used = make([]bool, len(inputs))
		} else if s.Width != width || !slices.Equal(inputs, s.Inputs) {
			return report
		}
		if n := s.Nodes[s.Conclusion]; n.Op == logic.Const && n.Value == 0 {
			contradiction = true
		}
		for _, n := range s.Nodes {
			switch n.Op {
			case logic.Arg:
				used[n.Value] = true
			case logic.Const:
				if n.Sort == logic.BV64 && len(words) < 16 && !slices.Contains(words, n.Value) {
					words = append(words, n.Value)
				}
			}
		}
		predicates = append(predicates, c.Predicate)
	}
	if contradiction {
		report.Status = mc.Empty
		return report
	}
	if len(predicates) == 0 {
		// The implementation supplies zeros using the target signature.
		report.Status = mc.Witnessed
		return report
	}
	// Unused positions can stay zero. Enumerate every Bool and byte value
	// with a mixed-radix counter, without computing a product that may wrap.
	values := make([]uint64, len(inputs))
	digits := make([]int, len(inputs))
	radix := make([]int, len(inputs))
	exhaustive := true
	for i, t := range inputs {
		if !used[i] {
			continue
		}
		switch t {
		case logic.Bool:
			radix[i] = 2
		case logic.BV8:
			radix[i] = 256
		case logic.BV64:
			radix[i] = len(words)
			exhaustive = false
		}
	}
	for work := maxWork; work >= cost; work -= cost {
		ok := true
		for _, p := range predicates {
			holds, err := p.Eval(values)
			if err != nil {
				return report
			}
			if !holds {
				ok = false
				break
			}
		}
		if ok {
			report.Status, report.Witness = mc.Witnessed, values
			return report
		}
		i := 0
		for ; i < len(inputs); i++ {
			digits[i]++
			if digits[i] < radix[i] {
				values[i] = uint64(digits[i])
				if inputs[i] == logic.BV64 {
					values[i] = words[digits[i]]
				}
				break
			}
			digits[i], values[i] = 0, 0
		}
		if i == len(inputs) {
			if exhaustive {
				report.Status = mc.Empty
			}
			return report
		}
	}
	return report
}
