package core

import (
	"fmt"
	"maps"
	"slices"
	"strings"
)

// A single table covers local temporaries and every callee. Go package
// paths never become Lean identifiers. Number collisions in sorted key order.
type leanRecord struct {
	name        string
	projections []string
}

func recordLayout(p *Program, kind string) (map[string]leanRecord, string) {
	schemas := map[string]Record{}
	var collect func(*Program)
	collect = func(q *Program) {
		maps.Copy(schemas, q.Records)
		for _, child := range q.Callees {
			collect(child)
		}
	}
	collect(p)
	if len(schemas) == 0 {
		return nil, ""
	}
	table := make(map[string]leanRecord)
	used := map[string]bool{}
	var b strings.Builder
	legacy := kind == "move" || kind == "sequence"
	v := view{p: p, signed: true, machine: !legacy}
	for _, key := range slices.Sorted(maps.Keys(schemas)) {
		r := schemas[key]
		base := r.Name
		if base == "" {
			base = "Anonymous"
		}
		name := base
		for n := 2; used[name]; n++ {
			name = fmt.Sprintf("%s_%d", base, n)
		}
		used[name] = true
		spec := leanRecord{name: "GoRecords.«" + name + "»"}
		pool := legacy && key == p.Inputs[0]
		if pool {
			spec.name = "Pool"
		}
		fmt.Fprintf(&b, "structure %s where\n", spec.name)
		for i, f := range r.Fields {
			label := "«f_" + f.Name + "»"
			if f.Name == "_" {
				label = fmt.Sprintf("blank%d", i)
			}
			if pool {
				label = strings.ToLower(f.Name)
			}
			spec.projections = append(spec.projections, label)
			fmt.Fprintf(&b, "  %s : %s\n", label, v.leanType(f.Type))
		}
		b.WriteString("  deriving DecidableEq, Repr\n\n")
		table[key] = spec
	}
	return table, b.String()
}

// Only the two historical transfer contracts require these exact labels.
func transferShape(p *Program) bool {
	return len(p.Inputs) > 0 && slices.Equal(p.Records[p.Inputs[0]].Fields, []Field{{"A", "uint64"}, {"B", "uint64"}})
}

func (v *view) width(t string) int {
	switch t {
	case "uint8":
		return 8
	case "uint64":
		return 64
	default:
		return v.p.Bits
	}
}
