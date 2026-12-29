package main

import (
	"errors"
	"fmt"
	"go/types"
	"math"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

// model is one way in which Vergo describes a function: on its own, or as part
// of a rule that compares its results with given ones.
type model struct {
	function  *function
	platform  string
	route     string // direct or rule
	refused   string // why there is no model
	file      string // of the refusal, or empty
	line      int
	program   *core.Program
	lean      string
	abi       core.RenderInterface
	leanError string
	equal     map[string]int // calls with the result of compiled Go, by evaluator
	endless   int            // calls that used up their fuel
	wrong     []mismatch
}

// mismatch is a call for which a model differs from compiled Go.
type mismatch struct {
	by        string // eval or lean
	call      call
	got, want string
	results   []core.Value // of the model in Go, if it returned
}

func (m *model) observed(p probe, by, got string) {
	switch got {
	case p.want:
		m.equal[by]++
	case "exhausted":
		m.endless++
	default:
		m.wrong = append(m.wrong, mismatch{by: by, call: p.call, got: got, want: p.want})
	}
}

// ruleSource writes rules that say what the functions return. The expected
// results are inputs, so that only the model decides whether they are right. A
// rule holds for a pointer that is nil, like most rules that people write.
func ruleSource(pkg string, fs []function) string {
	var b strings.Builder
	for _, f := range fs {
		var params, args, results, conds, missing []string
		for i, t := range f.Params {
			if pointer(t) {
				missing = append(missing, fmt.Sprintf("p%d == nil", i))
			}
			params = append(params, fmt.Sprintf("p%d %s", i, typeName(t)))
			args = append(args, fmt.Sprintf("p%d", i))
		}
		ok := true
		for i, t := range f.Results {
			params = append(params, fmt.Sprintf("w%d %s", i, typeName(t)))
			results = append(results, fmt.Sprintf("r%d", i))
			c := sameResult(fmt.Sprintf("r%d", i), fmt.Sprintf("w%d", i), t)
			ok = ok && c != ""
			conds = append(conds, c)
		}
		if ok {
			test := ""
			if len(missing) != 0 {
				test = "\tif " + strings.Join(missing, " || ") + " {\n\t\treturn true\n\t}\n"
			}
			fmt.Fprintf(&b, "func Rule%s(%s) bool {\n%s\t%s := %s(%s)\n\treturn %s\n}\n\n", f.Name, strings.Join(params, ", "), test, strings.Join(results, ", "), f.Name, strings.Join(args, ", "), strings.Join(conds, " && "))
		}
	}
	imports := ""
	for _, name := range []string{"math", "slices", "context"} {
		if strings.Contains(b.String(), name+".") {
			imports += "import \"" + name + "\"\n"
		}
	}
	return "//go:build go1.22\n\npackage " + pkg + "\n\n" + imports + "\n" + b.String()
}

func typeName(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string {
		if p.Path() == "context" || p.Path() == "iter" {
			return p.Name() // The driver imports them.
		}
		return ""
	})
}

func sameResult(r, w string, t types.Type) string {
	if b, ok := t.Underlying().(*types.Basic); ok {
		switch b.Kind() {
		case types.Float64:
			return fmt.Sprintf("(math.Float64bits(float64(%s)) == math.Float64bits(float64(%s)) || %s != %s && %s != %s)", r, w, r, r, w, w)
		case types.Float32:
			return fmt.Sprintf("(math.Float32bits(float32(%s)) == math.Float32bits(float32(%s)) || %s != %s && %s != %s)", r, w, r, r, w, w)
		}
	}
	if s, ok := t.Underlying().(*types.Slice); ok && types.Comparable(s.Elem()) && !hasFloat(s.Elem()) {
		return fmt.Sprintf("slices.Equal(%s, %s)", r, w)
	}
	if types.Comparable(t) && !hasFloat(t) {
		return r + " == " + w
	}
	return ""
}

func hasFloat(t types.Type) bool {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&types.IsFloat != 0
	case *types.Slice:
		return hasFloat(u.Elem())
	case *types.Array:
		return hasFloat(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if hasFloat(f.Type()) {
				return true
			}
		}
	}
	return false
}

// loadModels asks Vergo for both models of each function, for the platform in
// the environment. The rules must already be in the directory.
func loadModels(dir string, fs []function, routes ...string) ([]*model, error) {
	if len(fs) == 0 {
		return nil, nil
	}
	platform := os.Getenv("GOARCH")
	names := make([]string, len(fs))
	for i, f := range fs {
		names[i] = f.Name
	}
	var out []*model
	add := func(f *function, route string, p *core.Program, refused string) *model {
		m := &model{function: f, platform: platform, route: route, refused: refused, program: p, equal: map[string]int{}}
		if refused == "" && len(p.UnknownCalls()) != 0 && !slices.ContainsFunc(f.Params, faked) {
			m.refused = "calls unknown code"
		}
		if m.refused == "" {
			// A model that does not render was not accepted.
			err := core.Validate(p)
			if err == nil {
				_, m.abi, err = core.RenderWithInterface(p, "auto")
			}
			if err != nil {
				m.refused = err.Error()
			} else if m.lean, m.abi, err = core.RenderBody(p, "auto"); err != nil {
				m.leanError = err.Error()
			}
		}
		out = append(out, m)
		return m
	}
	if slices.Contains(routes, "direct") {
		roots, errs, err := core.LoadEach(dir, ".", names)
		if err != nil {
			return nil, err
		}
		for i := range fs {
			if slices.ContainsFunc(fs[i].Params, pointer) {
				continue // Its model says what is behind the pointer afterwards.
			}
			if errs[i] != nil {
				m := add(&fs[i], "direct", nil, errs[i].Error())
				m.file, m.line = errorLine(m.refused)
				continue
			}
			add(&fs[i], "direct", roots[i], "")
		}
	}
	if !slices.Contains(routes, "rule") {
		return out, nil
	}
	report, _, err := core.LoadRules(dir, nil, ".")
	if err != nil {
		return nil, fmt.Errorf("%w: %v", err, report.Errors)
	}
	for _, r := range report.Rules {
		i := slices.Index(names, strings.TrimPrefix(r.Name, "Rule"))
		if i < 0 {
			continue
		}
		if r.Status != core.RuleReady {
			m := add(&fs[i], "rule", nil, r.Issue.Message)
			if at := r.Issue.Location; at != nil && !strings.HasPrefix(filepath.Base(at.File), "zz_") {
				m.file, m.line = filepath.Base(at.File), at.Line
			} else if at := laterPosition.FindStringSubmatch(m.refused); at != nil {
				m.file = at[1]
				fmt.Sscan(at[2], &m.line)
			}
			continue
		}
		add(&fs[i], "rule", r.Program, "")
	}
	return out, nil
}

var (
	errorPosition = regexp.MustCompile(`^(\S+)\.go:(\d+):\d+: `)
	laterPosition = regexp.MustCompile(`\((\w+\.go):(\d+)\)$`)
)

func errorLine(msg string) (file string, line int) {
	if m := errorPosition.FindStringSubmatch(msg); m != nil {
		file = m[1] + ".go"
		fmt.Sscan(m[2], &line)
	}
	return file, line
}

// probes returns the calls that a model can be compared on.
func (m *model) probes(calls []call) []probe {
	if m.refused != "" {
		return nil
	}
	var out []probe
	for _, c := range calls {
		p := probe{model: m, call: c, want: "panic"}
		values := c.Args
		if m.route == "rule" {
			outs := c.Out
			if c.Panic != "" {
				outs = nil
				for _, t := range m.function.Results {
					outs = append(outs, zero(t))
				}
			} else {
				p.want = "true"
			}
			if m.missing(c) {
				p.want = "true"
			}
			values = slices.Concat(c.Args, outs)
		} else if c.Panic == "" {
			p.want = ""
		}
		ts := slices.Concat(m.function.Params, m.function.Results)
		p.call.Args = m.shapes(values, ts[:len(values)], m.program.Inputs)
		p.call.Out = m.shapes(c.Out, m.function.Results, m.program.Results)
		out = append(out, p)
	}
	return out
}

// shapes gives values that the driver wrote the form that the model has for them.
// The driver says of each slice and map whether it is nil.
func (m *model) shapes(vs []core.Value, ts []types.Type, schemas []string) []core.Value {
	out := slices.Clone(vs)
	for i := range out {
		schema := ""
		if i < len(schemas) {
			schema = schemas[i]
		}
		out[i] = m.shape(out[i], ts[i], schema)
	}
	return out
}

func (m *model) shape(v core.Value, t types.Type, schema string) core.Value {
	made := v.Word
	items, pair := m.program.NilPair(schema)
	if pair {
		schema = items
	}
	v.Fields = slices.Clone(v.Fields)
	each := func(t types.Type, schema string) {
		for i := range v.Fields {
			v.Fields[i] = m.shape(v.Fields[i], t, schema)
		}
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		v.Word = 0
		each(u.Elem(), strings.TrimPrefix(schema, "[]"))
	case *types.Array:
		_, elem, _ := strings.Cut(schema, "]")
		each(u.Elem(), elem)
	case *types.Map:
		v.Word = 0
		_, elem, _ := strings.Cut(schema, "]")
		for i, entry := range v.Fields {
			v.Fields[i] = core.Value{Fields: []core.Value{entry.Fields[0], m.shape(entry.Fields[1], u.Elem(), elem)}}
		}
	case *types.Pointer:
		field := ""
		if r := m.program.Records[schema]; len(r.Fields) == 2 {
			field = r.Fields[1].Type
		}
		if len(v.Fields) == 2 {
			v.Fields[1] = m.shape(v.Fields[1], u.Elem(), field)
		}
	case *types.Struct:
		r := m.program.Records[schema]
		var fields []core.Value
		for i, x := range v.Fields {
			if slices.ContainsFunc(r.Skipped, func(f core.SkippedField) bool { return f.Index == i }) {
				continue
			}
			field := ""
			if n := len(fields); n < len(r.Fields) {
				field = r.Fields[n].Type
			}
			fields = append(fields, m.shape(x, u.Field(i).Type(), field))
		}
		v.Fields = fields
	}
	if pair {
		return core.Value{Fields: []core.Value{{Word: made}, v}}
	}
	return v
}

// notNil says of each list in a result that it is not nil if it has elements. The
// model can leave that open.
func (m *model) notNil(v core.Value, t string) core.Value {
	r := m.program.Records[t]
	if len(r.Fields) != len(v.Fields) {
		return v
	}
	v.Fields = slices.Clone(v.Fields)
	for i, f := range r.Fields {
		v.Fields[i] = m.notNil(v.Fields[i], f.Type)
	}
	if _, pair := m.program.NilPair(t); pair && len(v.Fields[1].Slice)+len(v.Fields[1].Fields) != 0 {
		v.Fields[0].Word = 1
	}
	return v
}

// missing reports whether c passes nil for a pointer.
func (m *model) missing(c call) bool {
	for i, t := range m.function.Params {
		if pointer(t) && c.Args[i].Fields[0].Word == 0 {
			return true
		}
	}
	return false
}

func zero(t types.Type) core.Value {
	switch u := t.Underlying().(type) {
	case *types.Struct:
		var v core.Value
		for f := range u.Fields() {
			v.Fields = append(v.Fields, zero(f.Type()))
		}
		return v
	case *types.Array:
		if b, ok := u.Elem().Underlying().(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
			return core.Value{Slice: make([]uint64, u.Len())}
		}
		return core.Value{Fields: slices.Repeat([]core.Value{zero(u.Elem())}, int(u.Len()))}
	}
	return core.Value{}
}

// checkEval runs the intermediate form of the model. It reports whether Lean can
// be compared on the same call.
func checkEval(p probe) bool {
	m := p.model
	if m.abi.MemoryWidth() != 0 || m.program.HasStorage() || m.program.MapOrder {
		return false // It works on a memory, or gets the order of a map as an argument.
	}
	want := p.want
	if want == "true" {
		want = "[{1 [] []}]"
	} else if want == "" {
		want = fmt.Sprint(m.withoutNaNs(p.call.Out))
	}
	p.want = plain(want)
	args := slices.Clone(p.call.Args)
	for i, t := range m.function.Params {
		if r, ok := m.program.Records[m.program.Inputs[i]]; ok && r.Variant && faked(t) {
			args[i] = outside(m.program.Records, r, true)
		}
	}
	got, err := core.ExecuteValid(m.program, args, fuel, p.call.answers(m.program))
	for i, t := range m.program.Results {
		if i < len(got.Results) {
			got.Results[i] = m.notNil(got.Results[i], t)
		}
	}
	var text string
	switch {
	case p.want != "panic" && errors.Is(got.Cause, core.ErrRange):
		return false // The model panics where Go has some number.
	case err != nil && strings.Contains(err.Error(), "exceeds evaluator limit"):
		return false
	case errors.Is(err, core.ErrFuel) || err == nil && got.Status == core.Exhausted:
		text = "exhausted"
	case err != nil:
		text = "error: " + err.Error()
	case got.Status == core.Panicked:
		text = "panic"
	case got.Status == core.Returned:
		text = plain(fmt.Sprint(m.withoutNaNs(got.Results)))
	default:
		text = fmt.Sprintf("status %v", got.Status)
	}
	before := len(m.wrong)
	m.observed(p, "eval", text)
	if len(m.wrong) > before && got.Status == core.Returned {
		m.wrong[before].results = got.Results
	}
	return true
}

// withoutNaNs writes every NaN in the results of the function in one way,
// because the model does not say which NaN it is.
func (m *model) withoutNaNs(results []core.Value) []core.Value {
	if m.route == "rule" || len(results) != len(m.function.Results) {
		return results
	}
	out := slices.Clone(results)
	for i, t := range m.function.Results {
		if hasFloat(t) {
			out[i] = withoutNaNs(out[i], t)
		}
	}
	return out
}

func withoutNaNs(v core.Value, t types.Type) core.Value {
	elem := func(int) types.Type { return nil }
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if u.Kind() == types.Float32 && math.IsNaN(float64(math.Float32frombits(uint32(v.Word)))) || u.Kind() == types.Float64 && math.IsNaN(math.Float64frombits(v.Word)) {
			v.Word = 1
		}
		return v
	case *types.Slice:
		elem = func(int) types.Type { return u.Elem() }
	case *types.Array:
		elem = func(int) types.Type { return u.Elem() }
	case *types.Struct:
		elem = func(i int) types.Type { return u.Field(i).Type() }
	}
	v.Fields = slices.Clone(v.Fields)
	for i := range v.Fields {
		v.Fields[i] = withoutNaNs(v.Fields[i], elem(i))
	}
	return v
}

func plain(s string) string { return strings.ReplaceAll(s, "<nil>", "[]") }

func makesDigest(p *core.Program) bool {
	return p.UsesDigest() || slices.ContainsFunc(p.Callees, makesDigest)
}

// leanProbe fills in the Lean terms, unless the comparison cannot write them.
func leanProbe(p probe) (probe, bool) {
	m := p.model
	if len(m.program.UnknownCalls()) != 0 {
		return p, false // Lean does not know the answers.
	}
	if makesDigest(m.program) {
		return p, false // Lean does not know the checksums.
	}
	if m.leanError != "" || m.observe("") == "" || m.abi.MemoryWidth() != 0 {
		return p, false
	}
	for i, t := range m.function.Params {
		if r, ok := m.program.Records[m.program.Inputs[i]]; ok && r.Variant && faked(t) {
			return p, false // The value of an interface that the function only keeps.
		}
	}
	n := 0
	var args strings.Builder
	for _, b := range m.abi.Binders {
		if b.Padding {
			if b.Name != "fuel" {
				return p, false
			}
			fmt.Fprintf(&args, " %d", fuel)
			continue
		}
		if n == len(p.call.Args) {
			return p, false
		}
		fmt.Fprintf(&args, " (%s : %s)", leanLiteral(p.call.Args[n], b.Value), b.Value.LeanType)
		n++
	}
	if n != len(p.call.Args) {
		return p, false
	}
	p.args = args.String()
	if p.want == "" {
		if len(m.abi.Results) != len(p.call.Out) {
			return p, false
		}
		var parts []string
		for i, t := range m.abi.Results {
			if !noRecords(t) || hasFloat(m.function.Results[i]) {
				return p, false
			}
			parts = append(parts, leanText(p.call.Out[i], t))
		}
		p.want = strings.Join(parts, " ")
	}
	return p, true
}
