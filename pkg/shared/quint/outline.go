package quint

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"
)

// Outline lists what a Go driver for a model has to handle.
type Outline struct {
	Module string `json:"module"`
	// Vars are the model's variables as traces name them. In an instance of a
	// parameterized module these are qualified, as in main::instance::x.
	Vars []OutlineVar `json:"vars"`
	// Actions are the steps that a trace can record, in the order of the model.
	Actions []OutlineAction `json:"actions"`
	// Records are the record types that the model names.
	Records []OutlineVar `json:"records,omitempty"`
	// Predicates and Observations can be checked by name. Quint leaves out the
	// unused ones of an instance.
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

// Outline compiles spec and reads the state and steps of its main module. An
// empty main selects Quint's default, the module named after the file. Quint
// also checks invariant, unless it is empty.
func (r *Runner) Outline(ctx context.Context, spec, main, invariant string) (*Outline, error) {
	spec, err := specPath(spec)
	if err != nil {
		return nil, err
	}
	// Quint can exit before it has written a large result to a pipe.
	out, err := os.CreateTemp("", "vergo-outline-*.json")
	if err != nil {
		return nil, err
	}
	defer os.Remove(out.Name())
	defer out.Close()
	args := append([]string{"compile", "--target=json"}, runFlags(main, invariant, 0, 0, "")...)
	cmd, err := r.command(ctx, "", append(args, spec)...)
	if err != nil {
		return nil, err
	}
	var stderr strings.Builder
	cmd.Stdout, cmd.Stderr = out, &stderr
	runErr := cmd.Run()
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if _, err := out.Seek(0, io.SeekStart); err != nil {
		return nil, err
	}
	data, err := io.ReadAll(out)
	if err != nil {
		return nil, err
	}
	if runErr != nil {
		message := strings.TrimSpace(stderr.String())
		if message == "" {
			message = strings.TrimSpace(string(data))
		}
		return nil, compileError(runErr, message, invariant)
	}
	return readOutline(data)
}

// MissingInvariant is the error for a model without the invariant.
type MissingInvariant struct{ Name string }

func (e *MissingInvariant) Error() string {
	return fmt.Sprintf("the model has no val named %s", e.Name)
}

func compileError(err error, message, invariant string) error {
	var missing []string
	for _, name := range []string{"init", "step"} {
		if strings.Contains(message, "Name '"+name+"' not found") {
			missing = append(missing, name)
		}
	}
	switch {
	case message == "":
		return fmt.Errorf("quint compile: %w", err)
	case len(missing) > 0:
		return fmt.Errorf("the model needs an action named %s", strings.Join(missing, " and one named "))
	case invariant != "" && strings.Contains(message, "Name '"+invariant+"' not found"):
		return &MissingInvariant{invariant}
	}
	return fmt.Errorf("Quint cannot compile the model:\n%s", message)
}

type outlineExpr struct {
	ID     json.Number
	Kind   string
	Name   string
	Opcode string
	Args   []outlineExpr
	Expr   *outlineExpr
	Opdef  *outlineDef
}

type outlineDef struct {
	Kind, Name, Qualifier string
	TypeAnnotation        *Type
	Expr                  *outlineExpr
	Type                  *Type
}

func readOutline(data []byte) (*Outline, error) {
	var ir struct {
		Stage, Main string
		Errors      []json.RawMessage
		Modules     []struct {
			Name         string
			Declarations []outlineDef
		}
		Types map[string]struct{ Type Type }
	}
	if err := json.Unmarshal(data, &ir); err != nil {
		return nil, fmt.Errorf("read Quint compilation: %w", err)
	}
	if ir.Stage != "compiling" || len(ir.Errors) != 0 {
		return nil, errors.New("Quint did not compile the model")
	}
	w := outlineWalk{defs: map[string]*outlineDef{}, types: func(e *outlineExpr) Type {
		if e == nil {
			return Type{}
		}
		return ir.Types[e.ID.String()].Type
	}}
	o := &Outline{Module: ir.Main}
	found := false
	for _, m := range ir.Modules {
		if m.Name != ir.Main {
			continue
		}
		found = true
		for i := range m.Declarations {
			d := &m.Declarations[i]
			switch {
			case d.Kind == "typedef" && d.Type != nil && d.Type.Kind == "rec":
				o.Records = append(o.Records, OutlineVar{ShortName(d.Name), *d.Type})
			case d.Kind == "var" && d.TypeAnnotation != nil:
				o.Vars = append(o.Vars, OutlineVar{d.Name, *d.TypeAnnotation})
			case d.Kind == "def" && d.Expr != nil:
				w.defs[d.Name] = d
				name := ShortName(d.Name)
				switch {
				case d.Name == "q::inv":
					if err := w.checkInvariant(d.Expr); err != nil {
						return nil, err
					}
				case strings.HasPrefix(d.Name, "q::"):
				case d.Qualifier == "observation":
					o.Observations = append(o.Observations, name)
				case d.Qualifier == "val" && w.types(d.Expr).Kind == "bool":
					o.Predicates = append(o.Predicates, name)
				}
			}
		}
	}
	step := w.defs["q::step"]
	if !found || step == nil || len(o.Vars) == 0 {
		return nil, fmt.Errorf("module %q needs variables, init and step", ir.Main)
	}
	ends, err := w.walk(step.Expr, []outlineStep{{}}, 0)
	if err != nil {
		return nil, err
	}
	byName := map[string]string{}
	index := map[string]int{}
	for _, end := range ends {
		if end.label == "" {
			return nil, errors.New("a branch of step has no action name, so a trace cannot say which step ran. Move each branch into a named action")
		}
		slices.SortFunc(end.picks, func(a, b OutlineVar) int { return strings.Compare(a.Name, b.Name) })
		key := end.key()
		if old, ok := byName[end.label]; ok {
			if old != key {
				return nil, fmt.Errorf("action %q can run with different nondet picks. Give each combination its own named action", end.label)
			}
			// One way without a condition is enough.
			a := &o.Actions[index[end.label]]
			a.Conditional = a.Conditional && end.conditional
			continue
		}
		byName[end.label] = key
		index[end.label] = len(o.Actions)
		o.Actions = append(o.Actions, OutlineAction{end.label, end.picks, end.conditional})
	}
	if len(o.Actions) == 0 {
		return nil, errors.New("step has no named actions")
	}
	return o, nil
}

// outlineStep is what a trace records about one way through step.
type outlineStep struct {
	label       string
	picks       []OutlineVar
	conditional bool
}

func (s outlineStep) key() string {
	var b strings.Builder
	b.WriteString(s.label)
	for _, p := range s.picks {
		fmt.Fprintf(&b, "\x00%s %s", p.Name, p.Type)
	}
	return b.String()
}

type outlineWalk struct {
	defs  map[string]*outlineDef
	types func(*outlineExpr) Type
}

// checkInvariant refuses an invariant of another type. Quint notices it only
// in the middle of a run.
func (w outlineWalk) checkInvariant(e *outlineExpr) error {
	if e.Kind == "app" && e.Opcode == "and" {
		for i := range e.Args {
			if err := w.checkInvariant(&e.Args[i]); err != nil {
				return err
			}
		}
		return nil
	}
	switch t := w.types(e); t.Kind {
	case "bool", "var", "":
		return nil
	default:
		name := "the invariant"
		if e.Kind == "name" {
			name += " " + ShortName(e.Name)
		}
		return fmt.Errorf("%s must be true or false, but its type is %s", name, t)
	}
}

// walk follows how Quint 0.35 names a step. Each any starts afresh, and the
// first named action inside the chosen branch names the step. Every nondet on
// the way is an active pick.
func (w outlineWalk) walk(e *outlineExpr, in []outlineStep, depth int) ([]outlineStep, error) {
	const limit = 4096
	if depth > 200 || len(in) > limit {
		return nil, errors.New("step has too many nested actions to outline")
	}
	switch e.Kind {
	case "lambda":
		if e.Expr != nil {
			return w.walk(e.Expr, in, depth+1)
		}
	case "let":
		if e.Opdef == nil || e.Expr == nil {
			return nil, errors.New("invalid Quint let expression")
		}
		if e.Opdef.Qualifier == "nondet" {
			pick := OutlineVar{ShortName(e.Opdef.Name), w.types(e.Opdef.Expr)}
			out := make([]outlineStep, len(in))
			for i, s := range in {
				if slices.ContainsFunc(s.picks, func(p OutlineVar) bool { return p.Name == pick.Name }) {
					where := "one step"
					if s.label != "" {
						where = "the action " + s.label
					}
					return nil, fmt.Errorf("two nondet picks in %s are both named %q. If one of them is in step, move it into the actions that use it. Otherwise rename one", where, pick.Name)
				}
				out[i] = outlineStep{s.label, append(slices.Clone(s.picks), pick), s.conditional}
			}
			in = out
		} else if e.Opdef.Qualifier == "action" {
			w.defs[e.Opdef.Name] = e.Opdef
		}
		return w.walk(e.Expr, in, depth+1)
	case "name", "app":
		name := e.Name
		if e.Kind == "app" {
			name = e.Opcode
		}
		if d := w.defs[name]; d != nil {
			if d.Qualifier != "action" {
				return onCondition(in), nil
			}
			out := slices.Clone(in)
			for i := range out {
				if out[i].label == "" {
					out[i].label = ShortName(name)
				}
			}
			return w.walk(d.Expr, out, depth+1)
		}
		switch name {
		case "actionAll":
			var err error
			for i := range e.Args {
				if in, err = w.walk(&e.Args[i], in, depth+1); err != nil {
					return nil, err
				}
			}
			return in, nil
		case "actionAny":
			fresh := slices.Clone(in)
			for i := range fresh {
				fresh[i].label = ""
			}
			return w.branches(e.Args, fresh, depth)
		case "ite":
			if len(e.Args) == 3 {
				return w.branches(e.Args[1:], in, depth)
			}
		case "assign", "matchVariant":
		default:
			return onCondition(in), nil
		}
	}
	return in, nil
}

// onCondition marks steps that also need a plain expression to be true.
func onCondition(in []outlineStep) []outlineStep {
	out := slices.Clone(in)
	for i := range out {
		out[i].conditional = true
	}
	return out
}

func (w outlineWalk) branches(args []outlineExpr, in []outlineStep, depth int) ([]outlineStep, error) {
	var out []outlineStep
	seen := map[string]bool{}
	for i := range args {
		ends, err := w.walk(&args[i], in, depth+1)
		if err != nil {
			return nil, err
		}
		for _, end := range ends {
			if key := fmt.Sprint(end.conditional, end.key()); !seen[key] {
				seen[key] = true
				out = append(out, end)
			}
		}
	}
	return out, nil
}
