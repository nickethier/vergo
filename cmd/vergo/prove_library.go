package main

import (
	_ "embed"
	"slices"
	"strings"
	"sync"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_join.lean
var ruleJoin string

//go:embed rule_case.lean
var ruleCase string

//go:embed rule_replace.lean
var ruleReplace string

//go:embed rule_fields.lean
var ruleFields string

//go:embed rule_path.lean
var rulePath string

//go:embed rule_repeat.lean
var ruleRepeat string

// A textLibrary proves once what a function of package strings returns. The
// proof of a rule shows that the function in its model is the same, and then
// uses the result in place of the function's loops.
type textLibrary struct {
	packages  []string // of the functions, or nil for package strings
	functions []string
	module    string
	// name is the prefix of its tactics. For each function it also has a command
	// such as link_join, which finds the function in a model.
	name  string
	build func() (check.Compiled, error)
}

var textLibraries = []textLibrary{
	{nil, []string{"Join"}, "RuleJoin", "join", libraryModule("RuleJoin", &ruleJoin, splitModule)},
	{nil, []string{"Repeat"}, "RuleRepeat", "repeat", libraryModule("RuleRepeat", &ruleRepeat, splitModule)},
	// Before the next one, because a byte of its result can come from that one.
	{nil, []string{"Replace"}, "RuleReplace", "replace", libraryModule("RuleReplace", &ruleReplace, splitModule)},
	// Before the next one too, because a part can come from its result.
	{nil, []string{"Fields"}, "RuleFields", "fields", libraryModule("RuleFields", &ruleFields, runeSplitModule)},
	{nil, []string{"ToLower", "ToUpper"}, "RuleCase", "case", libraryModule("RuleCase", &ruleCase, runeModule)},
	{[]string{"path", "internal/filepathlite"}, []string{"Clean"}, "RulePath", "path", libraryModule("RulePath", &rulePath, splitModule)},
}

// runeSplitModule has what a library about both searches and characters imports.
func runeSplitModule() (check.Compiled, error) {
	runes, err := runeModule()
	if err != nil {
		return check.Compiled{}, err
	}
	searches, err := splitModule()
	return runes.With(searches), err
}

// libraryModule compiles a library when a rule first needs it.
func libraryModule(name string, source *string, imported func() (check.Compiled, error)) func() (check.Compiled, error) {
	return sync.OnceValues(func() (check.Compiled, error) {
		base, err := imported()
		if err != nil {
			return check.Compiled{}, err
		}
		return check.CompileCached(check.Module{Name: name, Source: *source}, base)
	})
}

// withLibraries adds what is known about the functions of package strings that p
// runs to a proof and its library.
func withLibraries(p *core.Program, proof string, library func() (check.Compiled, error)) (string, func() (check.Compiled, error)) {
	var used []textLibrary
	var imports, links strings.Builder
	for _, l := range textLibraries {
		found := false
		for _, name := range l.functions {
			for _, ns := range functionNamespaces(p, "", l.packages, name) {
				links.WriteString("link_" + strings.ToLower(name) + " " + ns + "\n")
				found = true
			}
		}
		if found {
			used = append(used, l)
			imports.WriteString("import " + l.module + "\n")
		}
	}
	if len(used) == 0 {
		return proof, library
	}
	// The rule prover uses these tactics in every search.
	for _, t := range []struct{ name, between string }{{"facts", "; "}, {"fits", " | "}, {"rule", " | "}} {
		var each []string
		for _, l := range used {
			call := l.name + "_" + t.name
			if t.name == "facts" {
				call = "(try " + call + ")"
			}
			each = append(each, call)
		}
		body := strings.Join(each, t.between)
		if t.between == " | " {
			body = "first | " + body
		}
		links.WriteString("macro_rules | `(tactic| library_" + t.name + ") => `(tactic| (" + body + "))\n")
	}
	proof = strings.Replace(proof, "import RuleLoop\n", "import RuleLoop\n"+imports.String(), 1)
	proof = strings.Replace(proof, "\n\n", "\n\n"+links.String()+"\n", 1)
	return proof, func() (check.Compiled, error) {
		all, err := library()
		for _, l := range used {
			if err != nil {
				return all, err
			}
			var c check.Compiled
			c, err = l.build()
			all = all.With(c)
		}
		return all, err
	}
}

// functionNamespaces lists where the model of p has the named function of
// one of the packages, or of package strings if there are none.
func functionNamespaces(p *core.Program, ns string, packages []string, name string) []string {
	if packages == nil {
		packages = []string{"strings"}
	}
	if ns != "" && p.Bits == 64 && slices.Contains(packages, p.Package) && p.Function == name {
		return []string{ns[1:]}
	}
	var out []string
	for i, c := range p.Callees {
		out = append(out, functionNamespaces(c, ns+"."+core.CalleeNamespace(i), packages, name)...)
	}
	return out
}
