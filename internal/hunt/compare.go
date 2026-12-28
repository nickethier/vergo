package main

import (
	"errors"
	"fmt"
	"go/types"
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
// results are inputs, so that only the model decides whether they are right.
func ruleSource(pkg string, fs []function) string {
	var b strings.Builder
	for _, f := range fs {
		var params, args, results, conds []string
		for i, t := range f.Params {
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
			fmt.Fprintf(&b, "func Rule%s(%s) bool {\n\t%s := %s(%s)\n\treturn %s\n}\n\n", f.Name, strings.Join(params, ", "), strings.Join(results, ", "), f.Name, strings.Join(args, ", "), strings.Join(conds, " && "))
		}
	}
	imports := ""
	for _, name := range []string{"math", "slices"} {
		if strings.Contains(b.String(), name+".") {
			imports += "import \"" + name + "\"\n"
		}
	}
	return "package " + pkg + "\n\n" + imports + "\n" + b.String()
}

func typeName(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string { return "" })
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
			values = slices.Concat(c.Args, outs)
		} else if c.Panic == "" {
			p.want = ""
		}
		p.call.Args = values
		out = append(out, p)
	}
	return out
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

// checkEval runs the intermediate form of the model.
func checkEval(p probe) {
	m := p.model
	want := p.want
	if want == "true" {
		want = "[{1 [] []}]"
	} else if want == "" {
		want = fmt.Sprint(p.call.Out)
	}
	p.want = plain(want)
	args := slices.Clone(p.call.Args)
	for i, t := range m.function.Params {
		if r, ok := m.program.Records[m.program.Inputs[i]]; ok && r.Variant && faked(t) {
			args[i] = outside(m.program.Records, r, true)
		}
	}
	got, err := core.ExecuteValid(m.program, args, fuel, p.call.answers(m.program))
	var text string
	switch {
	case errors.Is(err, core.ErrFuel) || err == nil && got.Status == core.Exhausted:
		text = "exhausted"
	case err != nil:
		text = "error: " + err.Error()
	case got.Status == core.Panicked:
		text = "panic"
	case got.Status == core.Returned:
		text = plain(fmt.Sprint(got.Results))
	default:
		text = fmt.Sprintf("status %v", got.Status)
	}
	before := len(m.wrong)
	m.observed(p, "eval", text)
	if len(m.wrong) > before && got.Status == core.Returned {
		m.wrong[before].results = got.Results
	}
}

func plain(s string) string { return strings.ReplaceAll(s, "<nil>", "[]") }

// leanProbe fills in the Lean terms, unless the comparison cannot write them.
func leanProbe(p probe) (probe, bool) {
	m := p.model
	if len(m.program.UnknownCalls()) != 0 {
		return p, false // Lean does not know the answers.
	}
	if m.leanError != "" || m.observe("") == "" || m.abi.MemoryWidth() != 0 {
		return p, false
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
