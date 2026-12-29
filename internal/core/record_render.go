package core

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
)

var typeWord = regexp.MustCompile(`«[^»]*»|[A-Za-z]+`)

// rooted names Lean's own types in full where a Go struct has the same name. A
// structure in GoRecords finds that struct first.
func rooted(typ string, structs map[string]bool) string {
	return typeWord.ReplaceAllStringFunc(typ, func(word string) string {
		if structs[word] {
			return "_root_." + word
		}
		return word
	})
}

// A single table covers local temporaries and every callee. Go package
// paths never become Lean identifiers. Number collisions in sorted key order.
type leanRecord struct {
	name        string
	projections []string
}

func recordLayout(p *Program, projection proofProjection) (map[string]leanRecord, string) {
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
	legacy := projection == poolProjection
	keys := slices.Sorted(maps.Keys(schemas))
	for _, key := range keys {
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
		for i, f := range r.Fields {
			label := "«f_" + f.Name + "»"
			if f.Name == "_" {
				label = fmt.Sprintf("blank%d", r.goIndex(i))
			}
			if pool {
				label = strings.ToLower(f.Name)
			}
			spec.projections = append(spec.projections, label)
		}
		if r.Linked {
			spec.projections = []string{"«f_NonNil»", "«f_Value»"}
		}
		table[key] = spec
	}

	// Preserve stable names while declaring each dependency before its users.
	var b strings.Builder
	v := view{p: p, records: table, schemas: schemas, signed: true, machine: !legacy}
	emitted := map[string]bool{}
	var emit func(string)
	emit = func(key string) {
		if emitted[key] {
			return
		}
		r := schemas[key]
		if r.Linked {
			emit(pointed(key)) // It declares both.
			return
		}
		emitted[key] = true
		for _, f := range r.Fields {
			for _, t := range typesIn(f.Type) {
				if _, ok := schemas[t]; ok && !pointsTo(t, key) {
					emit(t)
				}
			}
		}
		spec := table[key]
		if linked := pointerKey(key); schemas[linked].Linked {
			b.WriteString(v.linkedType(table[linked].name, linked, spec, r, used))
		}
		if len(r.Skipped) != 0 {
			names := make([]string, len(r.Skipped))
			for i, f := range r.Skipped {
				names[i] = f.Name
			}
			fmt.Fprintf(&b, "/-- Go fields that are not modeled: %s. -/\n", strings.Join(names, ", "))
		}
		fmt.Fprintf(&b, "structure %s where\n", spec.name)
		for i, f := range r.Fields {
			fmt.Fprintf(&b, "  %s : %s\n", spec.projections[i], rooted(v.leanType(f.Type), used))
		}
		b.WriteString("  deriving DecidableEq, Repr\n\n")
		if linked := pointerKey(key); schemas[linked].Linked {
			b.WriteString(v.linkedDefinitions(table[linked].name, linked, spec, r))
		}
	}
	for _, key := range keys {
		emit(key)
	}
	return table, b.String()
}

// typesIn returns the types that the Lean type of a field names: the field's
// own, or those in its list or map at any depth, as in map[int]map[string]T.
func typesIn(t string) []string {
	if elem, ok := listElem(t); ok {
		return typesIn(elem)
	}
	if key, elem, ok := mapType(t); ok {
		return append(typesIn(key), typesIn(elem)...)
	}
	return []string{t}
}

// Only the two historical transfer contracts require these exact labels.
func transferShape(p *Program) bool {
	return len(p.Inputs) > 0 && slices.Equal(p.Records[p.Inputs[0]].Fields, []Field{{"A", "uint64"}, {"B", "uint64"}})
}

func (v *view) width(t string) int {
	if width := unsignedWidth(t, v.p.Bits); width != 0 {
		return width
	}
	return v.p.Bits
}
