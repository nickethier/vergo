package core

import (
	"fmt"
	"go/token"
	"go/types"
	"iter"
	"maps"
	"slices"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// SkippedField is a Go struct field that has no model. It is not one of the
// record's Fields, so no expression can refer to it.
type SkippedField struct {
	Index int    `json:"index"` // position in the Go struct
	Name  string `json:"name"`
	Type  string `json:"type"`
}

const skippedFieldsKey = "skipped_fields."

// Skipping is sound because every use of such a field is rejected, here and
// for a second time in Validate. Two receivers that agree on the modeled
// fields then produce the same results and the same writes, whatever the
// skipped fields hold or point to.
func skippedAssumption(record string, skipped []SkippedField) (key, text string) {
	name := strings.TrimPrefix(record, "record:")
	fields := make([]string, len(skipped))
	for i, f := range skipped {
		fields[i] = fmt.Sprintf("%s (%s)", f.Name, f.Type)
	}
	return skippedFieldsKey + name, fmt.Sprintf("%s has fields that are not modeled: %s. The code never reads them, and sets them only in a struct that it made. So nothing else in the result depends on them. The proof says nothing about their contents.", name, strings.Join(fields, ", "))
}

// exchanges reports whether a value of record id goes into or out of p. Only
// then can a contract, or a caller, hold a value with skipped fields.
func (p *Program) exchanges(id string) bool {
	var within func(string) bool
	within = func(t string) bool {
		if elem, ok := listElem(t); ok {
			t = elem
		} else if _, elem, ok := mapType(t); ok {
			t = elem
		}
		return t == id || slices.ContainsFunc(p.Records[t].Fields, func(f Field) bool { return within(f.Type) })
	}
	return slices.ContainsFunc(p.Inputs, within) || slices.ContainsFunc(p.Results, within)
}

// skippedAssumptions lists the rules of p and its callees by struct name.
func (p *Program) skippedAssumptions() []string {
	rules := map[string]string{}
	for key, text := range ModelAssumptions([]*Program{p}) {
		if strings.HasPrefix(key, skippedFieldsKey) {
			rules[key] = text
		}
	}
	var out []string
	for _, key := range slices.Sorted(maps.Keys(rules)) {
		out = append(out, rules[key])
	}
	return out
}

func (v RenderValue) skippedAssumptions(yield func(string, string) bool) bool {
	if len(v.Skipped) != 0 && !yield(skippedAssumption(v.GoType, v.Skipped)) {
		return false
	}
	if v.Element != nil && !v.Element.skippedAssumptions(yield) {
		return false
	}
	for _, f := range v.Fields {
		if !f.Value.skippedAssumptions(yield) {
			return false
		}
	}
	return true
}

// skippedAssumptions projects the rule from the rendered interface, so that a
// receipt cannot lose it independently of the IR.
func (r RenderInterface) skippedAssumptions() iter.Seq2[string, string] {
	return func(yield func(string, string) bool) {
		r.yieldSkipped(yield)
	}
}

func (r RenderInterface) yieldSkipped(yield func(string, string) bool) bool {
	for _, b := range r.Binders {
		if !b.Value.skippedAssumptions(yield) {
			return false
		}
	}
	for _, v := range r.Results {
		if !v.skippedAssumptions(yield) {
			return false
		}
	}
	for _, q := range r.Callees {
		if !q.yieldSkipped(yield) {
			return false
		}
	}
	return true
}

// goIndex returns the position in the Go struct of modeled field i.
func (r Record) goIndex(i int) int {
	for _, f := range r.Skipped {
		if f.Index <= i {
			i++
		}
	}
	return i
}

// modelIndex is the inverse of goIndex. It returns -1 for a skipped field.
func (r Record) modelIndex(i int) int {
	n := i
	for _, f := range r.Skipped {
		if f.Index == i {
			return -1
		}
		if f.Index < i {
			n--
		}
	}
	return n
}

// modelPath translates the field indices of a chain of Go selectors.
func (l *lowering) modelPath(t string, path []int) ([]int, bool) {
	out := make([]int, len(path))
	for i, index := range path {
		r := l.p.Records[t]
		out[i] = r.modelIndex(index)
		if out[i] < 0 || out[i] >= len(r.Fields) {
			return nil, false
		}
		t = r.Fields[out[i]].Type
	}
	return out, true
}

// skipSet holds the structs of one call graph whose unsupported fields are
// skipped, with the structs they contain by value. They are the type of the
// root's receiver or, for a function, the types of its parameters and local
// variables. The type alone decides which fields are skipped, so every function
// in the graph shares one schema.
type skipSet struct {
	pointer  bool            // the root has a pointer receiver
	values   bool            // pointers are values, so every struct in the graph counts
	maps     bool            // map fields have a model, see mapField
	variants *variantSet     // interfaces with a model
	missed   bool            // a map field is skipped that could have one
	partial  map[string]bool // whether each struct has a skipped field at any depth
}

func recordKey(t types.Type) string {
	return "record:" + types.TypeString(t, func(p *types.Package) string { return p.Path() })
}

// modeledField reports whether a record can have a field of type t.
func modeledField(t types.Type, pointer bool) bool {
	t = types.Unalias(t)
	if _, ok := t.Underlying().(*types.Struct); ok && !zoneHandle(t) {
		named, ok := t.(*types.Named)
		return ok && packageType(named) || !ok && !pointer
	}
	if isError(t) {
		return false
	}
	switch p := primitive(t); p {
	case "":
		s, ok := t.Underlying().(*types.Slice)
		return ok && listElement(s.Elem(), nil)
	case zoneType:
		return !pointer
	default:
		return receiverLeaf(p)
	}
}

// listElement reports whether a field can be a slice of t. A struct needs a model
// for all of its fields, because nothing says which of them an element skips.
func listElement(t types.Type, outer []types.Type) bool {
	t = types.Unalias(t)
	named, ok := t.(*types.Named)
	if !ok || len(outer) == maxIRDepth || slices.Contains(outer, t) {
		return !ok && (primitive(t) == "string" || primitive(t) == "bool")
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return primitive(t) == "string" || primitive(t) == "bool"
	}
	if !packageType(named) {
		return false
	}
	outer = append(outer, t)
	for f := range st.Fields() {
		if s, ok := f.Type().Underlying().(*types.Slice); ok && primitive(types.Unalias(f.Type())) == "" {
			if !listElement(s.Elem(), outer) {
				return false
			}
		} else if _, ok := f.Type().Underlying().(*types.Struct); ok {
			if !listElement(f.Type(), outer) {
				return false
			}
		} else if !modeledField(f.Type(), false) {
			return false
		}
	}
	return true
}

// signatureSkips returns the structs that a root with this signature gets.
func signatureSkips(sig *types.Signature, maps bool, locals ...types.Type) *skipSet {
	if recv := sig.Recv(); recv != nil {
		t := types.Unalias(recv.Type())
		if ptr, ok := t.(*types.Pointer); ok {
			return newSkipSet(true, maps, ptr.Elem())
		}
		return newSkipSet(false, maps, t)
	}
	for v := range sig.Params().Variables() {
		t := v.Type()
		if s, ok := t.Underlying().(*types.Slice); ok {
			t = s.Elem()
		} else if m, ok := t.Underlying().(*types.Map); ok {
			t = m.Elem()
		}
		locals = append(locals, t)
	}
	return newSkipSet(false, maps, locals...)
}

// rootSkips also includes the local variables of a function, and of the functions
// that it calls in its own package.
func rootSkips(f *ssa.Function, maps bool) *skipSet {
	var locals []types.Type
	if f.Signature.Recv() == nil {
		locals = localStructTypes(f, f.Pkg, map[*ssa.Function]bool{})
	}
	return signatureSkips(f.Signature, maps, locals...)
}

// localStructTypes leaves out a variable that only becomes an interface value,
// such as a new error, because that has no contents in the model.
func localStructTypes(f *ssa.Function, pkg *ssa.Package, seen map[*ssa.Function]bool) []types.Type {
	if f == nil || f.Pkg != pkg || seen[f] {
		return nil
	}
	seen[f] = true
	var locals []types.Type
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			if v, ok := inst.(ssa.Value); ok && newStruct(v) {
				locals = append(locals, structPointer(v.Type()))
			}
			if c, ok := inst.(ssa.CallInstruction); ok {
				locals = append(locals, localStructTypes(c.Common().StaticCallee(), pkg, seen)...)
			}
			a, ok := inst.(*ssa.Alloc)
			if ok && !slices.ContainsFunc(*a.Referrers(), func(ref ssa.Instruction) bool {
				_, boxed := ref.(*ssa.MakeInterface)
				return boxed
			}) {
				locals = append(locals, a.Type().Underlying().(*types.Pointer).Elem())
			}
		}
	}
	return locals
}

// resultStructs returns the structs that a function with this signature may
// return a pointer to. Only SSA can tell whether they are new.
func resultStructs(sig *types.Signature) (structs []types.Type) {
	if hasPointerReceiver(sig) {
		return nil
	}
	for v := range sig.Results().Variables() {
		if named := structPointer(v.Type()); named != nil {
			structs = append(structs, named)
		}
	}
	return structs
}

// inLocal reports whether addr is in one of the function's own variables, or in
// a new struct that a call returned.
func inLocal(addr ssa.Value) bool {
	root, _ := addressPath(addr)
	_, local := root.(*ssa.Alloc)
	return local || newStruct(root)
}

// findInitializers returns the instructions that only set skipped fields of
// structs in f's own variables, as a constructor does with a map or a lock. They
// have no effect that the model could describe, because nothing reads such a
// field, and they cannot panic.
func (s *skipSet) findInitializers(f *ssa.Function) map[ssa.Instruction]bool {
	out := map[ssa.Instruction]bool{}
	for _, b := range f.Blocks {
		for _, inst := range b.Instrs {
			addr, ok := inst.(*ssa.FieldAddr)
			if !ok {
				continue
			}
			holder := addr.X.Type().Underlying().(*types.Pointer).Elem()
			if !s.covers(holder) || s.models(holder, holder.Underlying().(*types.Struct).Field(addr.Field).Type()) {
				continue
			}
			root, _ := addressPath(addr)
			if _, made := root.(*ssa.Alloc); !made && (s.values || !newStruct(root)) {
				continue // As a value, a pointer that a call returned may be nil.
			}
			parts := []ssa.Instruction{addr}
			for _, ref := range *addr.Referrers() {
				store, ok := ref.(*ssa.Store)
				if !ok || store.Addr != addr {
					parts = nil
					break
				}
				made, ok := initialValue(store.Val, store)
				if !ok {
					parts = nil
					break
				}
				parts = append(append(parts, store), made...)
			}
			for _, part := range parts {
				out[part] = true
			}
		}
	}
	return out
}

// maxInitialSize bounds the memory that an initializer asks for, so that the
// allocation cannot panic for its size.
const maxInitialSize = 1 << 16

// initialValue reports whether v is a constant, a function or a new object that
// only user holds, and returns the instructions that make it.
func initialValue(v ssa.Value, user ssa.Instruction) ([]ssa.Instruction, bool) {
	var parts []ssa.Instruction
	var of ssa.Value // what v is made from
	small := func(size ssa.Value) bool {
		if size == nil {
			return true
		}
		c, ok := size.(*ssa.Const)
		return ok && c.Value != nil && c.Int64() >= 0 && c.Int64() <= maxInitialSize
	}
	if isError(v.Type()) {
		return nil, true // It is lowered where it is computed.
	}
	switch v := v.(type) {
	case *ssa.Const, *ssa.Function:
		return nil, true
	case *ssa.Alloc:
	case *ssa.MakeMap:
		if !small(v.Reserve) {
			return nil, false
		}
	case *ssa.MakeChan:
		if !small(v.Size) {
			return nil, false
		}
	case *ssa.ChangeType:
		of = v.X
	case *ssa.ChangeInterface:
		of = v.X
	case *ssa.MakeInterface:
		of = v.X
	default:
		return nil, false
	}
	made := v.(ssa.Instruction)
	if refs := *v.Referrers(); len(refs) != 1 || refs[0] != user {
		return nil, false
	}
	if of != nil {
		var ok bool
		if parts, ok = initialValue(of, made); !ok {
			return nil, false
		}
	}
	return append(parts, made), true
}

// newSkipSet returns nil when every field of every struct has a model.
func newSkipSet(pointer, maps bool, structs ...types.Type) *skipSet {
	s := &skipSet{pointer: pointer, maps: maps, partial: map[string]bool{}}
	found := false
	for _, t := range structs {
		t = types.Unalias(t)
		if _, ok := t.Underlying().(*types.Struct); ok && modeledField(t, false) && s.visit(t) {
			found = true
		}
	}
	if !found {
		return nil
	}
	return s
}

// with adds the structs that a called function makes for itself. No caller has
// a value of such a type yet, because its own set would then hold the type.
func (s *skipSet) with(more *skipSet) *skipSet {
	if s == nil {
		return more
	}
	if more == nil || s.values {
		return s // Pointers that are values already cover every struct.
	}
	out := &skipSet{pointer: s.pointer, maps: s.maps, missed: s.missed || more.missed, partial: maps.Clone(s.partial)}
	for key, partial := range more.partial {
		if _, ok := out.partial[key]; !ok {
			out.partial[key] = partial
		}
	}
	return out
}

// visit records whether t, or a struct that it contains, has a skipped field.
func (s *skipSet) visit(t types.Type) bool {
	t = types.Unalias(t)
	st, ok := t.Underlying().(*types.Struct)
	if !ok || zoneHandle(t) {
		return false
	}
	key := recordKey(t)
	if partial, ok := s.partial[key]; ok {
		return partial
	}
	partial := false
	for f := range st.Fields() {
		if !s.models(t, f.Type()) {
			partial = true
			s.missed = s.missed || mapField(f.Type())
			continue
		}
		part := f.Type()
		if list, ok := part.Underlying().(*types.Slice); ok && s.values {
			part = list.Elem()
		}
		if named := structPointer(part); named != nil {
			part = named
		}
		if s.visit(part) {
			partial = true
		}
	}
	s.partial[key] = partial
	return partial
}

// covers reports whether t is one of the structs with a shared schema.
func (s *skipSet) covers(t types.Type) bool {
	if s == nil {
		return false
	}
	if _, ok := t.Underlying().(*types.Struct); !ok {
		return false
	}
	if s.values {
		s.visit(t)
		return !zoneHandle(t)
	}
	_, ok := s.partial[recordKey(types.Unalias(t))]
	return ok
}

// hidden reports whether a value of type t has a skipped field at any depth.
func (s *skipSet) hidden(t types.Type) bool {
	return s.covers(t) && s.partial[recordKey(types.Unalias(t))]
}

// check rejects every instruction that could observe a skipped field or let
// one out of the function inside a struct. Lowering and Validate fail closed
// without it. It runs first to name the field.
func (s *skipSet) check(l *lowering) error {
	if s == nil {
		return nil
	}
	fail := func(i ssa.Instruction, feature Feature, format string, args ...any) error {
		e := l.fail(i, fmt.Sprintf(format, args...))
		e.feature = feature
		return e
	}
	whole := func(i ssa.Instruction, use string, t types.Type) error {
		return fail(i, FeatureStruct, "%s %s, which has fields that are not modeled", use, t)
	}
	l.initializers = s.findInitializers(l.f)
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			if l.initializers[inst] || l.errorStructs[inst] {
				continue
			}
			var holder types.Type
			var index int
			switch v := inst.(type) {
			case *ssa.Field:
				holder, index = v.X.Type(), v.Field
			case *ssa.FieldAddr:
				holder, index = v.X.Type().Underlying().(*types.Pointer).Elem(), v.Field
			case *ssa.BinOp:
				if s.hidden(v.X.Type()) {
					return whole(v, "comparison of", v.X.Type())
				}
			case *ssa.ChangeType:
				if s.hidden(v.X.Type()) && !types.Identical(v.X.Type(), v.Type()) {
					return whole(v, "conversion of", v.X.Type())
				}
			case *ssa.MakeInterface:
				if isError(v.Type()) {
					continue // The model says nothing about the value.
				}
				t := types.Unalias(v.X.Type())
				if ptr, ok := t.(*types.Pointer); ok {
					t = ptr.Elem()
				}
				if s.hidden(t) && s.variants == nil { // The report lists the fields.
					return whole(v, "conversion to an interface of", v.X.Type())
				}
			case *ssa.Store:
				// A copy in a local variable is subject to these same rules.
				if s.hidden(v.Val.Type()) && !inLocal(v.Addr) {
					return whole(v, "assignment of", v.Val.Type())
				}
			case *ssa.Return:
				for i, r := range v.Results {
					t := types.Unalias(r.Type())
					if ptr, ok := t.(*types.Pointer); ok {
						if s.values {
							continue // The report lists the fields behind the pointer.
						}
						if returnsReceiverType(l.f.Signature) {
							continue // It must be the receiver, which the caller has already.
						}
						if ok, _ := returnsNew(l.f, i); ok {
							continue // The caller follows the same rules.
						}
						t = ptr.Elem()
					}
					if s.hidden(t) {
						return whole(v, "result of type", r.Type())
					}
				}
			}
			if holder == nil || !s.covers(holder) {
				continue
			}
			if f := holder.Underlying().(*types.Struct).Field(index); !s.models(holder, f.Type()) {
				if l.graph != nil && structPointer(f.Type()) != nil {
					l.refused = true
				}
				feature := typeFeature(f.Type())
				if primitive(types.Unalias(f.Type())) != "" {
					feature = FeatureStruct // The type has a model outside a struct.
				}
				return fail(inst, feature, "field %s of type %s is not modeled", f.Name(), f.Type())
			}
		}
	}
	return nil
}

// Results leave the function, so a contract could mistake a struct that lost
// its skipped fields for one that kept them. Only a new struct behind a pointer
// can have them, and the report then lists them.
func (p *Program) validateSkipped(details map[string]recordDetails, root bool) error {
	for id, r := range p.Records {
		names := map[string]bool{}
		for _, f := range r.Fields {
			names[f.Name] = f.Name != "_"
		}
		previous := -1
		for _, f := range r.Skipped {
			if f.Index <= previous || f.Index >= len(r.Fields)+len(r.Skipped) || !token.IsIdentifier(f.Name) || names[f.Name] || f.Type == "" {
				return fmt.Errorf("invalid skipped field %q in %q", f.Name, id)
			}
			previous = f.Index
			names[f.Name] = f.Name != "_"
		}
	}
	partial := func(t string) bool { return details[t].partial }
	results := p.Results
	if p.WritableReceiver && len(results) != 0 {
		results = results[:len(results)-1]
	}
	// The report lists the fields behind a pointer or in an error.
	reported := func(t string) bool { return p.Records[t].Pointer || t == errorRecord }
	complete := func(i int) bool {
		return !partial(results[i]) || reported(results[i]) || slices.Contains(p.NewResults, i)
	}
	for i := range results {
		if !complete(i) {
			return fmt.Errorf("a result has fields that are not modeled")
		}
	}
	slots := p.Slots
	if p.WritableReceiver && len(slots) != 0 {
		slots = slots[:len(slots)-1]
	}
	for i, slot := range slots {
		if partial(slot) && !reported(slot) && !slices.Contains(p.StructSlots, i) {
			return fmt.Errorf("a loop variable has fields that are not modeled")
		}
	}
	if p.hasMemory() && slices.ContainsFunc(p.Inputs, partial) {
		return fmt.Errorf("pointer arguments with fields that are not modeled")
	}
	// Where pointers are values, any of them can lead to such a field.
	pointers := slices.ContainsFunc(slices.Collect(maps.Values(p.Records)), func(r Record) bool { return r.Pointer })
	if root && !pointers && strings.Contains(p.Function, ".") && (len(p.Inputs) == 0 || !partial(p.Inputs[0])) {
		for id := range p.Records {
			if partial(id) {
				return fmt.Errorf("in a method, only the receiver can have fields that are not modeled")
			}
		}
	}
	return nil
}
