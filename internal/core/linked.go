package core

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A struct with a pointer to its own type is a node of a list or a tree. The
// model of pointers as values also works for these: nothing writes to a node
// that a pointer can reach, so a pointer is the same as what it leads to. It is
// a Lean type with the cases null and node, which only has values that end. An
// input could lead back to itself in Go, and the report says that it must not.
//
// Records keeps the pointer without Fields, because its Value would lead back to
// itself. fields has them. Nil is a constant, as it has no Value that could be zero.
// Vergo gives a node these fields only where the model without them fails.

const (
	LinkedValuesAssumptionKey = "linked_values"
	LinkedValuesAssumption    = "Lists and trees that go into the function end. No pointer in them leads back to where it came from, and each has fewer than 2^56 nodes, or 2^28 on a 32-bit target. A node counts once for each way to reach it."
)

// mostNodes is the greatest number of nodes that an input can have.
func mostNodes(bits int) uint64 { return uint64(1)<<(bits-8*bits/64) - 1 }

// pointed names the schema of what a pointer leads to.
func pointed(pointer string) string { return "record:" + strings.TrimPrefix(pointer, "record:*") }

// pointsTo reports whether pointer is a pointer to the struct of schema id.
func pointsTo(pointer, id string) bool { return pointer == pointerKey(id) }

// fields returns the fields of a record, also those of a pointer in a list.
func (p *Program) fields(t string) []Field {
	if r := p.Records[t]; !r.Linked {
		return r.Fields
	}
	return pointerLayout("", pointed(t)).Fields
}

func nilNode(t string) *Expr { return &Expr{Op: "const", Type: t, Value: "nil"} }

// linkedValues reports whether the call graph of p has lists or trees.
func (p *Program) linkedValues() bool {
	for _, r := range p.Records {
		if r.Linked {
			return true
		}
	}
	return slices.ContainsFunc(p.Callees, (*Program).linkedValues)
}

// leadsBack reports whether t is a pointer to the struct holder.
func leadsBack(holder, t types.Type) bool {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	return ok && types.Identical(ptr.Elem(), holder)
}

// isNode reports whether t is a struct with a pointer to its own type.
func isNode(t types.Type) bool {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return false
	}
	st, ok := named.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for f := range st.Fields() {
		if leadsBack(named, f.Type()) {
			return true
		}
	}
	return false
}

func (s *skipSet) linkedStruct(t types.Type) bool { return s != nil && isNode(t) && s.links() }

// links reports whether lists and trees have a model. Only code that they matter
// to may ask, because graph.direct leaves out an attempt if nobody does.
func (s *skipSet) links() bool {
	if !s.linked && s.values {
		noteMet(s.meetsNode)
	}
	return s.linked
}

// nodeField reports whether a node can hold a t besides its pointers: numbers,
// Booleans, strings and structs of those.
func nodeField(t types.Type, outer []types.Type) bool {
	if name := primitive(t); name == "string" || scalarType(name) {
		return true
	}
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || !declaredType(named) || isTime(t) || len(outer) == maxIRDepth {
		return false
	}
	st, ok := named.Underlying().(*types.Struct)
	if !ok {
		return false
	}
	for f := range st.Fields() {
		if f.Name() == "_" || !nodeField(f.Type(), append(outer, t)) {
			return false
		}
	}
	return true
}

// linkedPointer names the schema of a pointer to the node t.
func (l *lowering) linkedPointer(t types.Type, name string) string {
	value := recordKey(t)
	key := pointerKey(value)
	if l.p.Records == nil {
		l.p.Records = make(map[string]Record)
	}
	if _, ok := l.p.Records[value]; !ok && !slices.Contains(l.outer, value) && l.typ(t) == "" {
		return ""
	}
	l.p.Records[key] = Record{Name: strings.ToUpper(name[:1]) + name[1:] + "Pointer", Pointer: true, Linked: true}
	return key
}

// usesLinked reports whether f, or a function that it calls, handles a list or
// a tree.
func usesLinked(f *ssa.Function) bool { return findLinked(f, map[*ssa.Function]bool{}) }

func findLinked(f *ssa.Function, seen map[*ssa.Function]bool) bool {
	if f == nil || seen[f] {
		return false
	}
	seen[f] = true
	node := func(t types.Type) bool {
		if ptr, ok := types.Unalias(t).(*types.Pointer); ok {
			t = ptr.Elem()
		}
		return isNode(t)
	}
	for _, v := range f.Params {
		if node(v.Type()) {
			return true
		}
	}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok && node(v.Type()) {
				return true
			}
			if c, ok := inst.(ssa.CallInstruction); ok && findLinked(c.Common().StaticCallee(), seen) {
				return true
			}
		}
	}
	return false
}

// validateLinked checks the schema of a pointer in a list or tree, and that its
// node holds nothing else that could lead anywhere.
func (p *Program) validateLinked(id string, r Record) error {
	value := pointed(id)
	s, ok := p.Records[value]
	if len(r.Fields) != 0 || len(r.Skipped) != 0 || !strings.HasPrefix(id, "record:*") || !ok || s.Pointer || s.Variant ||
		!slices.ContainsFunc(s.Fields, func(f Field) bool { return f.Type == id }) {
		return fmt.Errorf("invalid pointer record %q", id)
	}
	var plain func(t string, depth int) bool
	plain = func(t string, depth int) bool {
		if t == "string" || scalarType(t) {
			return true
		}
		r, ok := p.Records[t]
		return ok && !r.Pointer && !r.Variant && len(r.Skipped) == 0 && t != timeRecord && depth < maxIRDepth &&
			!slices.ContainsFunc(r.Fields, func(f Field) bool { return !plain(f.Type, depth+1) })
	}
	for _, f := range s.Fields {
		if f.Type != id && !plain(f.Type, 0) || f.Name == "_" {
			return fmt.Errorf("invalid field %q of a node", f.Name)
		}
	}
	return nil
}

// validNode reports whether a is a list or tree of type t.
func (p *Program) validNode(t string, a Value) bool {
	nodes := uint64(0)
	value := p.Records[pointed(t)]
	var valid func(Value) bool
	valid = func(a Value) bool {
		if a.Word != 0 || a.Slice != nil {
			return false
		}
		if len(a.Fields) == 1 {
			return a.Fields[0].Word == 0 && a.Fields[0].Slice == nil && a.Fields[0].Fields == nil
		}
		if nodes++; len(a.Fields) != 2 || a.Fields[0].Word != 1 || a.Fields[0].Slice != nil || a.Fields[0].Fields != nil || nodes > maxIRSize {
			return false
		}
		node := a.Fields[1]
		if node.Word != 0 || node.Slice != nil || len(node.Fields) != len(value.Fields) {
			return false
		}
		for i, f := range value.Fields {
			if f.Type == t && !valid(node.Fields[i]) || f.Type != t && !p.validArgument(p.resolveType(f.Type), node.Fields[i]) {
				return false
			}
		}
		return true
	}
	return valid(a)
}

// linkedType declares the Lean type of a pointer to a node of type r.
func (v *view) linkedType(name, id string, node leanRecord, r Record, used map[string]bool) string {
	var b strings.Builder
	fmt.Fprintf(&b, "inductive %s where\n  | null\n  | node", name)
	for i, f := range r.Fields {
		fmt.Fprintf(&b, " (%s : %s)", node.projections[i], rooted(v.leanType(f.Type), used))
	}
	b.WriteString("\n  deriving DecidableEq, Repr\n\n")
	return b.String()
}

// linkedDefinitions follow the types of the pointer and of its node.
func (v *view) linkedDefinitions(name, id string, node leanRecord, r Record) string {
	var zeroes, names, blanks, bound, parts []string
	count, valid := []string{"1"}, []string{}
	for i, f := range r.Fields {
		x := fmt.Sprintf("x%d", i)
		names, parts = append(names, x), append(parts, "value."+node.projections[i])
		blanks, bound = append(blanks, "_"), append(bound, x)
		if f.Type == id {
			zeroes = append(zeroes, ".null")
			blanks[i] = x
			count, valid = append(count, x+".«nodes»"), append(valid, x+".«Valid»")
			continue
		}
		zeroes = append(zeroes, v.nodeZero(f.Type))
		domain := v.nodeDomain(x, f.Type)
		if len(domain) == 0 {
			bound[i] = "_"
		}
		valid = append(valid, domain...)
	}
	return fmt.Sprintf(`def %[1]s.«f_NonNil» : %[1]s → Bool
  | .null => false
  | .node .. => true
def %[1]s.«f_Value» : %[1]s → %[2]s
  | .null => ⟨%[3]s⟩
  | .node %[4]s => ⟨%[5]s⟩
def %[1]s.«of» (value : %[2]s) : %[1]s := .node %[6]s
def %[1]s.«nodes» : %[1]s → Nat
  | .null => 0
  | .node %[7]s => %[8]s
/-- What Go guarantees about each number and text in it. -/
def %[1]s.«Valid» : %[1]s → Prop
  | .null => True
  | .node %[10]s => %[9]s

`, name, node.name, strings.Join(zeroes, ", "), strings.Join(names, " "), strings.Join(names, ", "), strings.Join(parts, " "),
		strings.Join(blanks, " "), strings.Join(count, " + "), strings.Join(valid, " ∧ "), strings.Join(bound, " "))
}

// nodeZero is the zero value of a field of a node.
func (v *view) nodeZero(t string) string {
	r, ok := v.p.Records[t]
	if !ok {
		r, ok = v.schemas[t]
	}
	if !ok {
		return v.zeroTerm(t)
	}
	fields := make([]string, len(r.Fields))
	for i, f := range r.Fields {
		fields[i] = v.nodeZero(f.Type)
	}
	return "⟨" + strings.Join(fields, ", ") + "⟩"
}

// nodeDomain lists what the Go type of a field guarantees and its Lean type does
// not.
func (v *view) nodeDomain(name, t string) []string {
	if r, ok := v.schemas[t]; ok {
		var out []string
		for i, f := range r.Fields {
			out = append(out, v.nodeDomain(name+"."+v.records[t].projections[i], f.Type)...)
		}
		return out
	}
	d := valueDomain(t, v.leanType(t), v.p.Bits)
	switch {
	case d.Element != nil:
		return []string{fmt.Sprintf("(%s.length : Int) ≤ %s", name, d.Max)}
	case d.LeanType == "Int" || d.LeanType == "Nat":
		return []string{fmt.Sprintf("(%s ≤ %s ∧ %s ≤ %s)", d.Min, name, name, d.Max)}
	}
	return nil
}
