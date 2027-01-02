package quint

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/goint"
)

// Outline lists what a Go driver for a model has to handle.
type Outline struct {
	Module string `json:"module"`
	// Vars are the model's variables as traces name them.
	Vars []OutlineVar `json:"vars"`
	// Actions are the steps that a trace can record, in the order of the model.
	Actions []OutlineAction `json:"actions"`
	// Records are the record types that the model names.
	Records []OutlineVar `json:"records,omitempty"`
	// Predicates and Observations can be checked by name.
	Predicates   []string `json:"predicates"`
	Observations []string `json:"observations"`
}

type OutlineVar struct {
	Name string `json:"name"`
	Type Type   `json:"type"`
}

type OutlineAction struct {
	Name  string       `json:"name"`
	Picks []OutlineVar `json:"picks"`
	// Conditional is set if the model allows the action only in some states or
	// for some picks. A trace never has it anywhere else.
	Conditional bool `json:"conditional,omitempty"`
}

// Type is a Quint type in the compiler's JSON form.
type Type struct {
	Kind   string `json:"kind"`
	Name   string `json:"name,omitempty"`
	Elem   *Type  `json:"elem,omitempty"`
	Arg    *Type  `json:"arg,omitempty"`
	Res    *Type  `json:"res,omitempty"`
	Fields *Row   `json:"fields,omitempty"`
}

// Row holds the fields of a record, tuple or sum type.
type Row struct {
	Kind   string     `json:"kind"`
	Fields []RowField `json:"fields,omitempty"`
	Other  *Row       `json:"other,omitempty"`
}

type RowField struct {
	Name string `json:"fieldName"`
	Type Type   `json:"fieldType"`
}

// All returns the fields of a row and of the rows it extends.
func (r *Row) All() []RowField {
	var all []RowField
	for ; r != nil; r = r.Other {
		all = append(all, r.Fields...)
	}
	return all
}

func (t Type) String() string {
	of := func(t *Type) string {
		if t == nil {
			return "_"
		}
		return t.String()
	}
	switch t.Kind {
	case "int", "bool", "str":
		return t.Kind
	case "set":
		return "Set[" + of(t.Elem) + "]"
	case "list":
		return "List[" + of(t.Elem) + "]"
	case "fun":
		return of(t.Arg) + " -> " + of(t.Res)
	case "rec", "tup", "sum":
		var parts []string
		for _, f := range t.Fields.All() {
			switch {
			case t.Kind == "rec":
				parts = append(parts, f.Name+": "+f.Type.String())
			case t.Kind == "tup":
				parts = append(parts, f.Type.String())
			case f.Type.Kind == "tup" && len(f.Type.Fields.All()) == 0:
				parts = append(parts, f.Name)
			default:
				parts = append(parts, f.Name+"("+f.Type.String()+")")
			}
		}
		switch t.Kind {
		case "rec":
			return "{ " + strings.Join(parts, ", ") + " }"
		case "tup":
			return "(" + strings.Join(parts, ", ") + ")"
		}
		return strings.Join(parts, " | ")
	}
	return t.Name
}

// ShortName drops the module path from a name in a trace.
func ShortName(name string) string {
	if i := strings.LastIndex(name, "::"); i >= 0 {
		return name[i+2:]
	}
	return name
}

// Outline reads the state and steps of the main module of a spec. An empty main
// selects the module named after the file. Invariant must be in the model,
// unless it is empty.
func (Goint) Outline(ctx context.Context, spec, main, invariant string) (*Outline, error) {
	m, err := load(ctx, goint.Spec{File: spec, Module: main, Invariants: invariants(invariant)})
	if err != nil {
		return nil, err
	}
	o := &Outline{Module: m.outline.Module}
	for _, v := range m.outline.Vars {
		o.Vars = append(o.Vars, OutlineVar{m.vars[v.Name], typeOf(v.Type)})
	}
	if len(o.Vars) == 0 {
		return nil, fmt.Errorf("module %q needs variables, init and step", o.Module)
	}
	seen := map[string]bool{}
	// Names of imported types are only in the places that use them.
	var records func(t *goint.Type)
	records = func(t *goint.Type) {
		if t == nil {
			return
		}
		if t.Kind == "rec" && t.Name != "" && !seen[t.Name] {
			seen[t.Name] = true
			o.Records = append(o.Records, OutlineVar{ShortName(t.Name), typeOf(t)})
		}
		for _, a := range t.Args {
			records(a)
		}
		for _, f := range t.Fields {
			records(f.Type)
		}
	}
	for _, d := range m.outline.Types {
		records(d.Type)
	}
	for _, v := range m.outline.Vars {
		records(v.Type)
	}
	for _, a := range m.outline.Actions {
		for _, p := range a.Picks {
			records(p.Type)
		}
	}
	for _, d := range m.outline.Definitions {
		switch {
		case d.Qualifier == "observation":
			o.Observations = append(o.Observations, ShortName(d.Name))
		case d.Qualifier == "val" && d.Type != nil && d.Type.Kind == "bool", d.Qualifier == "invariant":
			o.Predicates = append(o.Predicates, ShortName(d.Name))
		}
	}
	index := map[string]int{}
	for _, a := range m.outline.Actions {
		if a.Name == "" {
			return nil, errors.New("a branch of step has no action name, so a trace cannot say which step ran. Move each branch into a named action")
		}
		out := OutlineAction{Name: a.Name, Conditional: a.Guarded}
		for _, p := range a.Picks {
			out.Picks = append(out.Picks, OutlineVar{p.Name, typeOf(p.Type)})
		}
		slices.SortFunc(out.Picks, func(a, b OutlineVar) int { return strings.Compare(a.Name, b.Name) })
		i, ok := index[a.Name]
		if !ok {
			index[a.Name] = len(o.Actions)
			o.Actions = append(o.Actions, out)
			continue
		}
		if fmt.Sprint(o.Actions[i].Picks) != fmt.Sprint(out.Picks) {
			return nil, fmt.Errorf("action %q can run with different nondet picks. Give each combination its own named action", a.Name)
		}
		// One way without a condition is enough.
		o.Actions[i].Conditional = o.Actions[i].Conditional && a.Guarded
	}
	if len(o.Actions) == 0 {
		return nil, errors.New("step has no named actions")
	}
	return o, nil
}

// MissingInvariant is the error for a model without the invariant.
type MissingInvariant struct{ Name string }

func (e *MissingInvariant) Error() string {
	return fmt.Sprintf("the model has no val named %s", e.Name)
}

// typeOf writes a type as Quint's compiler does.
func typeOf(t *goint.Type) Type {
	if t == nil {
		return Type{}
	}
	out := Type{Kind: t.Kind}
	arg := func(i int) *Type {
		if i >= len(t.Args) {
			return nil
		}
		a := typeOf(t.Args[i])
		return &a
	}
	switch t.Kind {
	case "set", "list":
		out.Elem = arg(0)
	case "fun":
		out.Arg, out.Res = arg(0), arg(1)
	case "const", "var":
		out.Name = t.Name
	case "rec", "tup", "sum":
		out.Fields = &Row{Kind: "row"}
		for _, f := range t.Fields {
			out.Fields.Fields = append(out.Fields.Fields, RowField{f.Name, typeOf(f.Type)})
		}
	}
	return out
}
