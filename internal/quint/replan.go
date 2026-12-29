package quint

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/itf"
)

// PlannedStep names an action, and the values that nondet picked for it.
type PlannedStep struct {
	Action string
	Picks  map[string]any
}

// ReplanOpts asks for runs that follow a plan. A plan lists indexes into Steps,
// in the order in which the actions should run.
type ReplanOpts struct {
	Spec, Main, Invariant, OutDir string
	Steps                         []PlannedStep
	Plans                         [][]int
	Samples                       int
	Seed                          string
}

// Replan runs the model with its choices narrowed down to those of a plan. Each
// sample takes one of the plans. Half of them also keep each pick that is still
// possible, and the others pick anew. Runs that cannot finish their plan, because
// the model does not allow the next action, are left out. The shortest come first. It returns runs of the original model, because a copy of the
// model only gains conditions, which can remove runs but never add one.
//
// Not every model can be narrowed down this way. Its step must choose between
// named actions, in the module that declares them.
func (r *Runner) Replan(ctx context.Context, opts ReplanOpts) (*GenerateResult, error) {
	spec, err := specPath(opts.Spec)
	if err != nil {
		return nil, err
	}
	dir, err := os.MkdirTemp("", "vergo-replan-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	ir, src, err := r.parseSource(ctx, spec, dir)
	if err != nil {
		return nil, err
	}
	file, text, err := narrow(ir, src, opts)
	if err != nil {
		return nil, err
	}
	copied, err := copySpec(spec, filepath.Join(dir, "model"), file, text)
	if err != nil {
		return nil, err
	}
	longest := 0
	for _, p := range opts.Plans {
		longest = max(longest, len(p))
	}
	gen, err := r.GenerateMBT(ctx, GenerateOpts{
		Spec: copied, Main: cmp.Or(opts.Main, strings.TrimSuffix(filepath.Base(spec), ".qnt")), Invariant: opts.Invariant, OutDir: opts.OutDir,
		Traces: opts.Samples, MaxSamples: opts.Samples, MaxSteps: longest, Seed: opts.Seed,
	})
	if err != nil {
		return nil, err
	}
	files := gen.TraceFiles
	gen.TraceFiles = nil
	steps := map[string]int{}
	for _, path := range files {
		data, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		data, steps[path], err = dropPlanVars(data, opts.Plans)
		if err != nil {
			return nil, err
		}
		if data == nil {
			continue
		}
		if err := os.WriteFile(path, data, 0o600); err != nil {
			return nil, err
		}
		gen.TraceFiles = append(gen.TraceFiles, path)
	}
	slices.SortStableFunc(gen.TraceFiles, func(a, b string) int { return cmp.Compare(steps[a], steps[b]) })
	return gen, nil
}

// planPrefix starts every name that narrow adds.
const planPrefix = "vergoPlan"

type parsedModule struct {
	ID           json.Number
	Name         string
	Declarations []struct {
		outlineDef
		ProtoName string
	}
}

// sourceMap says where Quint read each expression, as an offset in characters.
type sourceMap struct {
	SourceIndex map[string]string
	Map         map[string]sourceRange
}

type sourceRange struct {
	file       string
	start, end int // The end is part of the expression.
}

func (s *sourceRange) UnmarshalJSON(data []byte) error {
	var file json.Number
	var start, end struct{ Index int }
	if err := json.Unmarshal(data, &[]any{&file, &start, &end}); err != nil {
		return err
	}
	*s = sourceRange{file.String(), start.Index, end.Index}
	return nil
}

func (r *Runner) parseSource(ctx context.Context, spec, dir string) ([]parsedModule, *sourceMap, error) {
	irPath, mapPath := filepath.Join(dir, "ir.json"), filepath.Join(dir, "map.json")
	out, err := r.run(ctx, "", "parse", "--out="+irPath, "--source-map="+mapPath, spec)
	if err != nil {
		return nil, nil, out.diagnostic("parse", err)
	}
	var ir struct{ Modules []parsedModule }
	var src sourceMap
	for path, v := range map[string]any{irPath: &ir, mapPath: &src} {
		data, err := os.ReadFile(path)
		if err != nil {
			return nil, nil, err
		}
		if err := json.Unmarshal(data, v); err != nil {
			return nil, nil, fmt.Errorf("read Quint's parse result: %w", err)
		}
	}
	return ir.Modules, &src, nil
}

// copySpec copies a model with all that it imports, and replaces one file.
func copySpec(spec, dir, file string, text []byte) (string, error) {
	spec, err := filepath.Abs(spec)
	if err != nil {
		return "", err
	}
	_, files, err := SpecClosureSHA256(spec)
	if err != nil {
		return "", err
	}
	// Imports can climb out of the model's own directory.
	up := 0
	for rel := range files {
		if filepath.IsAbs(filepath.FromSlash(rel)) {
			return "", errors.New("the model imports a file on another volume")
		}
		up = max(up, strings.Count(rel, "../"))
	}
	root := filepath.Join(dir, strings.Repeat("d/", up))
	replaced := false
	for rel := range files {
		from := filepath.Join(filepath.Dir(spec), filepath.FromSlash(rel))
		data, err := os.ReadFile(from)
		if err != nil {
			return "", err
		}
		if sameFile(from, file) {
			data, replaced = text, true
		}
		to := filepath.Join(root, filepath.FromSlash(rel))
		if err := os.MkdirAll(filepath.Dir(to), 0o700); err != nil {
			return "", err
		}
		if err := os.WriteFile(to, data, 0o600); err != nil {
			return "", err
		}
	}
	if !replaced {
		return "", fmt.Errorf("%s is not part of the model", file)
	}
	return filepath.Join(root, filepath.Base(spec)), nil
}

func sameFile(a, b string) bool {
	x, err := os.Stat(a)
	if err != nil {
		return false
	}
	y, err := os.Stat(b)
	return err == nil && os.SameFile(x, y)
}

// planner finds the places where a model chooses its next step.
type planner struct {
	defs    map[string]*outlineDef // Of the module that declares step.
	outside map[string]*outlineDef // Actions of other modules, by short name.
	choices map[string]*planSite   // Alternatives of any, by expression id.
	picks   map[string]*planSite   // Sets that nondet picks from.
	nodes   int
}

type planSite struct {
	name   string          // Of the nondet pick.
	labels map[string]bool // Actions that traces can name on the way through it.
}

func note(sites map[string]*planSite, id json.Number, name string, labels map[string]bool) {
	s := sites[id.String()]
	if s == nil {
		s = &planSite{name, map[string]bool{}}
		sites[id.String()] = s
	}
	for l := range labels {
		s.labels[l] = true
	}
}

// walk returns the names that a trace can give to a step through e. It follows
// the same rules as outlineWalk.
func (p *planner) walk(e *outlineExpr, in map[string]bool, depth int) (map[string]bool, error) {
	if p.nodes++; depth > 200 || p.nodes > 100_000 {
		return nil, errors.New("step has too many nested actions")
	}
	switch e.Kind {
	case "lambda":
		if e.Expr != nil {
			return p.walk(e.Expr, in, depth+1)
		}
	case "let":
		if e.Opdef == nil || e.Expr == nil {
			return nil, errors.New("invalid Quint let expression")
		}
		if e.Opdef.Qualifier == "action" {
			return nil, errors.New("step has an action inside another definition")
		}
		out, err := p.walk(e.Expr, in, depth+1)
		if err != nil {
			return nil, err
		}
		if d := e.Opdef.Expr; e.Opdef.Qualifier == "nondet" && d != nil && d.Opcode == "oneOf" && len(d.Args) == 1 {
			note(p.picks, d.Args[0].ID, e.Opdef.Name, out)
		}
		return out, nil
	case "name", "app":
		name := e.Name
		if e.Kind == "app" {
			name = e.Opcode
		}
		if name == "init" || name == "step" {
			return nil, errors.New("an action of step uses init or step")
		}
		if d := p.defs[name]; d != nil {
			if d.Qualifier != "action" || d.Expr == nil {
				return in, nil
			}
			return p.walk(d.Expr, named(in, name), depth+1)
		}
		if d := p.outside[ShortName(name)]; d != nil {
			if chooses(d.Expr) {
				return nil, errors.New("an imported action chooses between others")
			}
			return named(in, name), nil
		}
		switch name {
		case "actionAll":
			var err error
			for i := range e.Args {
				if in, err = p.walk(&e.Args[i], in, depth+1); err != nil {
					return nil, err
				}
			}
		case "actionAny", "ite":
			args := e.Args
			if name == "ite" && len(args) == 3 {
				args = args[1:]
			}
			all := map[string]bool{}
			for i := range args {
				from := in
				if name == "actionAny" {
					from = map[string]bool{"": true}
				}
				out, err := p.walk(&args[i], from, depth+1)
				if err != nil {
					return nil, err
				}
				if name == "actionAny" {
					note(p.choices, args[i].ID, "", out)
				}
				for l := range out {
					all[l] = true
				}
			}
			return all, nil
		}
	}
	return in, nil
}

// named gives a name to the steps that have none yet.
func named(in map[string]bool, name string) map[string]bool {
	if !in[""] {
		return in
	}
	out := map[string]bool{ShortName(name): true}
	for l := range in {
		if l != "" {
			out[l] = true
		}
	}
	return out
}

func chooses(e *outlineExpr) bool {
	if e == nil {
		return false
	}
	if e.Opcode == "actionAny" || chooses(e.Expr) || e.Opdef != nil && chooses(e.Opdef.Expr) {
		return true
	}
	return slices.ContainsFunc(e.Args, func(a outlineExpr) bool { return chooses(&a) })
}

type insertion struct {
	at    int
	text  string
	outer int // The length of the expression, so that outer text goes outside.
	close bool
}

// narrow returns the file with init and step, with conditions added that make
// each run follow one of the plans.
func narrow(modules []parsedModule, src *sourceMap, opts ReplanOpts) (string, []byte, error) {
	main := cmp.Or(opts.Main, strings.TrimSuffix(filepath.Base(opts.Spec), ".qnt"))
	home, err := stepModule(modules, main)
	if err != nil {
		return "", nil, err
	}
	p := planner{defs: map[string]*outlineDef{}, outside: map[string]*outlineDef{}, choices: map[string]*planSite{}, picks: map[string]*planSite{}}
	for i := range modules {
		for j := range modules[i].Declarations {
			switch d := &modules[i].Declarations[j].outlineDef; {
			case d.Kind != "def":
			case &modules[i] == home:
				p.defs[d.Name] = d
			case d.Qualifier == "action":
				p.outside[d.Name] = d
			}
		}
	}
	begin, step := p.defs["init"], p.defs["step"]
	if begin == nil || begin.Expr == nil {
		return "", nil, errors.New("init and step are in different modules")
	}
	if _, err := p.walk(step.Expr, map[string]bool{"": true}, 0); err != nil {
		return "", nil, err
	}

	whole, ok := src.Map[home.ID.String()]
	if !ok {
		return "", nil, errors.New("Quint does not say where the module is")
	}
	var edits []insertion
	wrap := func(id json.Number, before, after string) error {
		at, ok := src.Map[id.String()]
		if !ok || at.file != whole.file || at.start < whole.start || at.end > whole.end || at.end < at.start {
			return errors.New("Quint does not say where an expression is")
		}
		n := at.end - at.start
		edits = append(edits, insertion{at.start, before, n, false}, insertion{at.end + 1, after, n, true})
		return nil
	}
	if err := wrap(begin.Expr.ID, "all { { ", fmt.Sprintf(` }, vergoPlanAt' = 0,
    { nondet vergoPlanN = 0.to(%d).oneOf() vergoPlanRun' = vergoPlanN },
    { nondet vergoPlanB = Set(true, false).oneOf() vergoPlanFree' = vergoPlanB } }`, len(opts.Plans)-1)); err != nil {
		return "", nil, err
	}
	if err := wrap(step.Expr.ID, "all { vergoPlanNow >= 0, { ", " }, vergoPlanAt' = vergoPlanAt + 1, vergoPlanRun' = vergoPlanRun, vergoPlanFree' = vergoPlanFree }"); err != nil {
		return "", nil, err
	}

	var defs strings.Builder
	defs.WriteString("\n  var vergoPlanAt: int\n  var vergoPlanRun: int\n  var vergoPlanFree: bool\n")
	plans := make([]string, len(opts.Plans))
	for i, plan := range opts.Plans {
		plans[i] = "List(" + joined(plan, strconv.Itoa) + ")"
	}
	fmt.Fprintf(&defs, "  pure val vergoPlanAll: List[List[int]] = List(%s)\n", strings.Join(plans, ", "))
	defs.WriteString("  val vergoPlanNow = if (vergoPlanAt < vergoPlanAll[vergoPlanRun].length()) vergoPlanAll[vergoPlanRun][vergoPlanAt] else -1\n")
	fmt.Fprintf(&defs, "  pure val vergoPlanActions: List[str] = List(%s)\n", joined(opts.Steps, func(s PlannedStep) string { return strconv.Quote(ShortName(s.Action)) }))
	defs.WriteString("  def vergoPlanAllows(names: Set[str]): bool = names.contains(vergoPlanActions[vergoPlanNow])\n")

	for id, site := range p.choices {
		labels := make([]string, 0, len(site.labels))
		for l := range site.labels {
			labels = append(labels, l)
		}
		slices.Sort(labels)
		if err := wrap(json.Number(id), "all { vergoPlanAllows(Set("+joined(labels, strconv.Quote)+")), { ", " } }"); err != nil {
			return "", nil, err
		}
	}
	ids := make([]string, 0, len(p.picks))
	for id := range p.picks {
		ids = append(ids, id)
	}
	slices.Sort(ids)
	for n, id := range ids {
		site := p.picks[id]
		var wanted []string
		for i, s := range opts.Steps {
			v, ok := s.Picks[site.name]
			if !ok || !site.labels[ShortName(s.Action)] {
				continue
			}
			lit, err := literal(v, 0)
			if err != nil {
				return "", nil, fmt.Errorf("pick %s: %w", site.name, err)
			}
			wanted = append(wanted, fmt.Sprintf("%d -> %s", i, lit))
		}
		if len(wanted) == 0 {
			continue
		}
		fmt.Fprintf(&defs, `  pure val vergoPlanWant%[1]d = Map(%[2]s)
  def vergoPlanPick%[1]d(from) =
    if (not(vergoPlanFree) and vergoPlanWant%[1]d.keys().contains(vergoPlanNow) and from.contains(vergoPlanWant%[1]d.get(vergoPlanNow))) Set(vergoPlanWant%[1]d.get(vergoPlanNow))
    else from
`, n, strings.Join(wanted, ", "))
		if err := wrap(json.Number(id), fmt.Sprintf("vergoPlanPick%d(", n), ")"); err != nil {
			return "", nil, err
		}
	}
	edits = append(edits, insertion{at: whole.end, text: defs.String(), close: true, outer: whole.end - whole.start})

	path := src.SourceIndex[whole.file]
	data, err := os.ReadFile(path)
	if err != nil {
		return "", nil, err
	}
	if bytes.Contains(data, []byte(planPrefix)) {
		return "", nil, fmt.Errorf("the model uses names that start with %s", planPrefix)
	}
	text := []rune(string(data))
	if whole.end >= len(text) || text[whole.end] != '}' {
		return "", nil, errors.New("Quint does not say where the module ends")
	}
	// At one place, text that ends an expression goes before text that starts
	// one. An outer expression starts first and ends last.
	slices.SortStableFunc(edits, func(a, b insertion) int {
		if c := cmp.Compare(a.at, b.at); c != 0 {
			return c
		}
		switch {
		case a.close && b.close:
			return cmp.Compare(a.outer, b.outer)
		case a.close:
			return -1
		case b.close:
			return 1
		}
		return cmp.Compare(b.outer, a.outer)
	})
	var out strings.Builder
	last := 0
	for _, e := range edits {
		out.WriteString(string(text[last:e.at]))
		out.WriteString(e.text)
		last = e.at
	}
	out.WriteString(string(text[last:]))
	return path, []byte(out.String()), nil
}

func joined[T any](list []T, format func(T) string) string {
	parts := make([]string, len(list))
	for i, v := range list {
		parts[i] = format(v)
	}
	return strings.Join(parts, ", ")
}

// stepModule finds the module that declares step. The main module can also be
// an instance of it.
func stepModule(modules []parsedModule, main string) (*parsedModule, error) {
	for range len(modules) {
		i := slices.IndexFunc(modules, func(m parsedModule) bool { return m.Name == main })
		if i < 0 {
			break
		}
		var from []string
		for _, d := range modules[i].Declarations {
			if d.Kind == "def" && d.Name == "step" && d.Expr != nil {
				return &modules[i], nil
			}
			if d.ProtoName != "" && slices.ContainsFunc(modules, func(m parsedModule) bool {
				return m.Name == d.ProtoName && slices.ContainsFunc(m.Declarations, func(d struct {
					outlineDef
					ProtoName string
				}) bool {
					return d.Name == "step"
				})
			}) {
				from = append(from, d.ProtoName)
			}
		}
		if len(from) != 1 {
			break
		}
		main = from[0]
	}
	return nil, errors.New("no module declares step")
}

// literal writes a value from a trace as a Quint expression.
func literal(v any, depth int) (string, error) {
	if depth > 50 {
		return "", errors.New("the value is nested too deeply")
	}
	list := func(name string, values []any) (string, error) {
		parts := make([]string, len(values))
		for i, e := range values {
			var err error
			if parts[i], err = literal(e, depth+1); err != nil {
				return "", err
			}
		}
		return name + "(" + strings.Join(parts, ", ") + ")", nil
	}
	switch v := v.(type) {
	case *big.Int:
		return v.String(), nil
	case bool:
		return strconv.FormatBool(v), nil
	case string:
		if strings.ContainsAny(v, "\"\\\r\n") {
			return "", errors.New("Quint has no way to write this text")
		}
		return `"` + v + `"`, nil
	case []any:
		return list("List", v)
	case itf.Set:
		return list("Set", v.Elements)
	case itf.Tuple:
		if len(v.Elements) < 2 {
			return "", errors.New("Quint has no way to write this tuple")
		}
		return list("", v.Elements)
	case itf.Map:
		parts := make([]string, len(v.Entries))
		for i, e := range v.Entries {
			pair, err := list("", []any{e.Key, e.Value})
			if err != nil {
				return "", err
			}
			parts[i] = pair
		}
		return "Set(" + strings.Join(parts, ", ") + ").setToMap()", nil
	case itf.Variant:
		if v.IsUnit() {
			return v.Tag, nil
		}
		return list(v.Tag, []any{v.Value})
	case map[string]any:
		if len(v) == 0 {
			return "", errors.New("Quint has no way to write an empty record")
		}
		names := make([]string, 0, len(v))
		for name := range v {
			if !simpleSelector.MatchString(name) {
				return "", fmt.Errorf("%q is not the name of a field", name)
			}
			names = append(names, name)
		}
		slices.Sort(names)
		for i, name := range names {
			field, err := literal(v[name], depth+1)
			if err != nil {
				return "", err
			}
			names[i] = name + ": " + field
		}
		return "{ " + strings.Join(names, ", ") + " }", nil
	}
	return "", fmt.Errorf("Quint has no way to write a value of type %T", v)
}

// dropPlanVars removes from a trace what narrow added to the model. It returns
// nil if the run did not finish its plan, and otherwise also its steps.
func dropPlanVars(data []byte, plans [][]int) ([]byte, int, error) {
	var doc map[string]json.RawMessage
	var states []map[string]json.RawMessage
	var vars []string
	if err := json.Unmarshal(data, &doc); err != nil {
		return nil, 0, err
	}
	if err := errors.Join(json.Unmarshal(doc["states"], &states), json.Unmarshal(doc["vars"], &vars)); err != nil {
		return nil, 0, fmt.Errorf("read a Quint trace: %w", err)
	}
	if len(states) == 0 {
		return nil, 0, errors.New("read a Quint trace: it has no states")
	}
	run := -1
	for name, raw := range states[0] {
		if ShortName(name) == planPrefix+"Run" {
			var n struct {
				Value string `json:"#bigint"`
			}
			if err := json.Unmarshal(raw, &n); err != nil {
				return nil, 0, fmt.Errorf("read a Quint trace: %w", err)
			}
			run, _ = strconv.Atoi(n.Value)
		}
	}
	if run < 0 || run >= len(plans) {
		return nil, 0, errors.New("a Quint trace does not name its plan")
	}
	if len(states)-1 != len(plans[run]) {
		return nil, 0, nil
	}
	added := func(name string) bool { return strings.HasPrefix(ShortName(name), planPrefix) }
	for _, s := range states {
		for name := range s {
			if added(name) {
				delete(s, name)
			}
		}
		const picked = "mbt::nondetPicks"
		if raw := s[picked]; raw != nil {
			var picks map[string]json.RawMessage
			if err := json.Unmarshal(raw, &picks); err != nil {
				return nil, 0, fmt.Errorf("read a Quint trace: %w", err)
			}
			for name := range picks {
				if added(name) {
					delete(picks, name)
				}
			}
			s[picked], _ = json.Marshal(picks)
		}
	}
	doc["vars"], _ = json.Marshal(slices.DeleteFunc(vars, added))
	doc["states"], _ = json.Marshal(states)
	data, err := json.Marshal(doc)
	return data, len(states) - 1, err
}
