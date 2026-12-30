package main

import (
	"fmt"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// The driver implements the interfaces that a function gets. A method returns
// the same in each call, and all slices of one type share an array with room
// behind them. A write that Vergo misses so shows up in a later answer.

// faked reports whether the driver can implement an interface of the package. A
// type of the driver must not implement a sealed one, because Vergo assumes that
// it knows them all.
func faked(t types.Type) bool {
	if isContext(t) {
		return true
	}
	named, ok := t.(*types.Named)
	return ok && !sealed(t) && named.Obj().Pkg() != nil && types.IsInterface(t) && t.Underlying().(*types.Interface).NumMethods() != 0 && fakeable(t, named.Obj().Pkg(), map[types.Type]bool{})
}

func isContext(t types.Type) bool {
	named, ok := t.(*types.Named)
	return ok && named.Obj().Pkg() != nil && named.Obj().Pkg().Path() == "context" && named.Obj().Name() == "Context"
}

// iterated returns the function that an iterator calls.
func iterated(t types.Type) *types.Signature {
	sig, ok := t.Underlying().(*types.Signature)
	if !ok || sig.Params().Len() != 1 || sig.Results().Len() != 0 {
		return nil
	}
	yield, ok := sig.Params().At(0).Type().Underlying().(*types.Signature)
	if !ok || yield.Results().Len() != 1 || !types.Identical(yield.Results().At(0).Type(), types.Typ[types.Bool]) {
		return nil
	}
	return yield
}

func isFunction(t types.Type) bool {
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

// runnable reports whether the driver can call the functions that a method with
// the parameters vs gets.
func runnable(vs *types.Tuple, variadic bool, pkg *types.Package, seen map[types.Type]bool) bool {
	n := 0
	for v := range vs.Variables() {
		if isFunction(v.Type()) {
			n++
			sig := v.Type().Underlying().(*types.Signature)
			for p := range sig.Params().Variables() {
				if isFunction(p.Type()) || !fakeable(p.Type(), pkg, seen) {
					return false
				}
			}
			if sig.Variadic() {
				return false
			}
		}
	}
	return n < 2 && (n == 0 || !variadic)
}

func sealed(t types.Type) bool {
	u, ok := t.Underlying().(*types.Interface)
	return ok && slices.ContainsFunc(slices.Collect(u.Methods()), func(f *types.Func) bool { return !f.Exported() })
}

// fakeable reports whether the driver can make values of a type that a method
// takes or returns. It does not import packages.
func fakeable(t types.Type, pkg *types.Package, seen map[types.Type]bool) bool {
	if isContext(t) {
		return true
	}
	if yield := iterated(t); yield != nil {
		return runnable(types.NewTuple(types.NewParam(0, nil, "", yield)), false, pkg, seen)
	}
	if named, ok := t.(*types.Named); ok && named.Obj().Pkg() != pkg {
		return named.Obj().Pkg() == nil
	}
	if seen[t] {
		return true
	}
	seen[t] = true
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return writable(t, pkg)
	case *types.Slice:
		return fakeable(u.Elem(), pkg, seen)
	case *types.Pointer:
		_, ok := u.Elem().Underlying().(*types.Struct)
		return ok && fakeable(u.Elem(), pkg, seen)
	case *types.Struct:
		for f := range u.Fields() {
			if !fakeable(f.Type(), pkg, seen) {
				return false
			}
		}
		return true
	case *types.Interface:
		if sealed(t) {
			return false
		}
		for m := range u.Methods() {
			if !runnable(m.Signature().Params(), m.Signature().Variadic(), pkg, seen) {
				return false
			}
			for _, vs := range []*types.Tuple{m.Signature().Params(), m.Signature().Results()} {
				for v := range vs.Variables() {
					if table, ok := v.Type().Underlying().(*types.Map); ok && vs == m.Signature().Params() && fakeable(table.Key(), pkg, seen) && fakeable(table.Elem(), pkg, seen) {
						continue // The method gets it.
					}
					if !fakeable(v.Type(), pkg, seen) {
						return false
					}
				}
			}
		}
		return true
	case *types.Signature, *types.Chan:
		return true // Stays nil. A struct can hold it, and the model skips it.
	}
	return false
}

// interfaces adds the interfaces that a value of type t can lead to.
func interfaces(t types.Type, out []*types.Named) []*types.Named {
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return interfaces(u.Elem(), out)
	case *types.Pointer:
		return interfaces(u.Elem(), out)
	case *types.Struct:
		for f := range u.Fields() {
			out = interfaces(f.Type(), out)
		}
	case *types.Interface:
		named, ok := t.(*types.Named)
		if !ok || named.Obj().Pkg() == nil || slices.Contains(out, named) {
			return out
		}
		out = append(out, named)
		if isContext(t) {
			return out
		}
		for m := range u.Methods() {
			for v := range m.Signature().Results().Variables() {
				out = interfaces(v.Type(), out)
				if yield := iterated(v.Type()); yield != nil {
					out = interfaces(yield.Params().At(0).Type(), out)
				}
			}
			for v := range m.Signature().Params().Variables() {
				if sig, ok := v.Type().Underlying().(*types.Signature); ok {
					for p := range sig.Params().Variables() {
						out = interfaces(p.Type(), out)
					}
				}
			}
		}
	}
	return out
}

// writeFakes adds a type for each interface that the functions get.
func writeFakes(b *strings.Builder, fs []function) {
	var all []*types.Named
	for _, f := range fs {
		for _, t := range f.Params {
			all = interfaces(t, all)
		}
	}
	for _, t := range all {
		name := t.Obj().Name()
		if isContext(t) {
			b.WriteString("\nfunc init() { huntFakes[reflect.TypeFor[context.Context]()] = huntFake{huntContext{}, func() { huntContext{}.Err() }} }\n")
			continue
		}
		fmt.Fprintf(b, "\ntype huntFake_%s struct{}\n\n", name)
		var calls strings.Builder
		for m := range t.Underlying().(*types.Interface).Methods() {
			var params, zeros, results []string
			sig, key := m.Signature(), name+"."+m.Name()
			var runs, spoils strings.Builder
			for i := range sig.Params().Len() {
				p := sig.Params().At(i).Type()
				if sig.Variadic() && i == sig.Params().Len()-1 {
					params = append(params, "_ ..."+typeName(p.(*types.Slice).Elem()))
					continue
				}
				params = append(params, fmt.Sprintf("p%d %s", i, typeName(p)))
				zeros = append(zeros, "*new("+typeName(p)+")")
				if f, ok := p.Underlying().(*types.Signature); ok {
					writeRuns(&runs, key, fmt.Sprintf("p%d", i), f, false)
				} else {
					fmt.Fprintf(&spoils, "huntSpoil(reflect.ValueOf(p%d)); ", i)
				}
			}
			fill := ""
			for i := range sig.Results().Len() {
				r := sig.Results().At(i).Type()
				results = append(results, fmt.Sprintf("r%d %s", i, typeName(r)))
				if yield := iterated(r); yield != nil {
					var body strings.Builder
					writeRuns(&body, key, "yield", yield, true)
					fill += fmt.Sprintf("huntAnswer(%q, %d, &r%d); r%d = func(yield %s) { %s}; r%d(nil); ", key, i, i, i, typeName(yield), &body, i)
					continue
				}
				fill += fmt.Sprintf("huntAnswer(%q, %d, &r%d); ", key, i, i)
			}
			fmt.Fprintf(b, "func (huntFake_%s) %s(%s) (%s) { %s%s%s%sreturn }\n", name, m.Name(), strings.Join(params, ", "), strings.Join(results, ", "), fill, &spoils, &runs, &spoils)
			fmt.Fprintf(&calls, " f.%s(%s);", m.Name(), strings.Join(zeros, ", "))
		}
		fmt.Fprintf(b, "\nfunc init() { huntFakes[reflect.TypeFor[%s]()] = huntFake{huntFake_%s{}, func() { var f huntFake_%s;%s }} }\n", name, name, name, calls.String())
	}
}

// writeRuns writes calls of the function f, which the method key got or which
// loops over what it returned. If f is nil, they only make up the arguments.
func writeRuns(b *strings.Builder, key, f string, sig *types.Signature, stops bool) {
	var args []string
	fmt.Fprintf(b, "times := huntTimes(%q); ", key+"·times")
	for i := range sig.Params().Len() {
		args = append(args, fmt.Sprintf("g%d", i))
		fmt.Fprintf(b, "var g%d %s; huntAnswer(%q, %d, &g%d); ", i, typeName(sig.Params().At(i).Type()), key+"·gives", i, i)
	}
	call := f + "(" + strings.Join(args, ", ") + ")"
	if stops {
		call = "if !" + call + " { return }"
	}
	for _, a := range args {
		fmt.Fprintf(b, "_ = %s; ", a)
	}
	fmt.Fprintf(b, "if %s != nil { for range times { %s } }; ", f, call)
}

// answerPart is one part of what a method returns.
type answerPart struct {
	Value core.Value
	Error bool
	In    []string // the struct fields that hold it, such as "example.com/p.box 1"
}

// otherKind is what a model has for an interface that holds a type which it does
// not know. See internal/core/variants.go.
const otherKind = 255

// outsideMessage is the message of the errors that the methods return.
const outsideMessage = "failed"

// answers gives the evaluator what the methods returned in Go. A model that looks
// into errors asks for more parts of each of them, and one that skips fields of a
// struct does not ask for these.
func (c call) answers(p *core.Program) func(core.Answer) core.Value {
	records := map[string]core.Record{}
	allRecords(p, records)
	r, detailed := records["record:error"]
	// huntAnswer keeps one error per method and result across calls.
	offsets := map[string]uint64{}
	if r.Identity != 0 {
		next := uint64(1)
		for _, method := range slices.Sorted(maps.Keys(c.Answers)) {
			offsets[method] = next
			next += uint64(len(c.Answers[method]))
		}
	}
	skipped := map[string]bool{}
	for id, r := range records {
		for _, f := range r.Skipped {
			skipped[fmt.Sprint(strings.TrimPrefix(id, "record:"), " ", f.Index)] = true
		}
	}
	return func(a core.Answer) core.Value {
		if strings.HasSuffix(a.Call, "·type") {
			return core.Value{} // No type of the driver has the methods of another interface.
		}
		if a.Call == "Context.Value" {
			return core.Value{} // The driver's context has no values.
		}
		var parts []core.Value
		for i, x := range c.Answers[a.Call] {
			if slices.ContainsFunc(x.In, func(f string) bool { return skipped[f] }) {
				continue
			}
			if detailed && x.Error {
				v := outside(records, r, x.Value.Word != 0)
				if r.Identity != 0 && x.Value.Word != 0 {
					v.Fields[r.Identity].Word = offsets[a.Call] + uint64(i)
				}
				parts = append(parts, flat(v)...)
			} else if len(x.In) != 0 && nilField(records, x.In[len(x.In)-1]) {
				parts = append(parts, core.Value{Word: x.Value.Word}, x.Value)
			} else {
				parts = append(parts, x.Value)
			}
		}
		if a.Part >= len(parts) {
			panic(fmt.Sprintf("no part %d of what %s returns", a.Part, a.Call))
		}
		return modeled(records, a.Type, parts[a.Part])
	}
}

// nilField reports whether the model says of a field of a struct whether it is nil.
// The field is written as in answerPart.
func nilField(records map[string]core.Record, in string) bool {
	id, index, _ := strings.Cut(in, " ")
	i, err := strconv.Atoi(index)
	r := records["record:"+id]
	n := i
	for _, f := range r.Skipped {
		if f.Index < i {
			n--
		}
	}
	return err == nil && n < len(r.Fields) && nilPair(records, r.Fields[n].Type)
}

func nilPair(records map[string]core.Record, t string) bool {
	_, ok := (&core.Program{Records: records}).NilPair(t)
	return ok
}

// modeled gives the structs in a list the form that a model has for them, without
// the fields that it skips.
func modeled(records map[string]core.Record, t string, v core.Value) core.Value {
	if nilPair(records, t) {
		return core.Value{Fields: []core.Value{{Word: v.Word}, modeled(records, records[t].Fields[1].Type, v)}}
	}
	out := v
	if elem, ok := strings.CutPrefix(t, "[]"); ok {
		out.Word, out.Fields = 0, nil // Word says whether the list is nil.
		for _, x := range v.Fields {
			out.Fields = append(out.Fields, modeled(records, elem, x))
		}
		return out
	}
	if to, ok := strings.CutPrefix(t, "record:*"); ok && len(v.Fields) == 2 {
		out.Fields = []core.Value{v.Fields[0], modeled(records, "record:"+to, v.Fields[1])}
		return out
	}
	r, ok := records[t]
	if !ok || len(v.Fields) != len(r.Fields)+len(r.Skipped) {
		return v
	}
	out.Fields = nil
	for i, x := range v.Fields {
		if !slices.ContainsFunc(r.Skipped, func(f core.SkippedField) bool { return f.Index == i }) {
			out.Fields = append(out.Fields, modeled(records, r.Fields[len(out.Fields)].Type, x))
		}
	}
	return out
}

// flat returns the parts of a value that is not a list.
func flat(v core.Value) []core.Value {
	if len(v.Fields) == 0 {
		return []core.Value{v}
	}
	var out []core.Value
	for _, f := range v.Fields {
		out = append(out, flat(f)...)
	}
	return out
}

// allRecords adds the structs that p and the functions that it calls know.
// Validate has checked that they agree about each struct.
func allRecords(p *core.Program, out map[string]core.Record) {
	maps.Copy(out, p.Records)
	for _, q := range p.Callees {
		allRecords(q, out)
	}
}

// outside is an interface with a value of a type that the model does not list.
func outside(records map[string]core.Record, r core.Record, set bool) core.Value {
	v := empty(records, r)
	if set {
		v.Fields[0].Word = otherKind
		for i := range outsideMessage {
			if r.Message != 0 {
				v.Fields[r.Message].Slice = append(v.Fields[r.Message].Slice, uint64(outsideMessage[i]))
			}
		}
	}
	return v
}

func empty(records map[string]core.Record, r core.Record) (v core.Value) {
	for _, f := range r.Fields {
		var x core.Value
		if inner, ok := records[f.Type]; ok {
			x = empty(records, inner)
		}
		v.Fields = append(v.Fields, x)
	}
	return v
}
