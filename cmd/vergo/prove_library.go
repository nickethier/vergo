package main

import (
	_ "embed"
	"slices"
	"strings"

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

//go:embed rule_escape.lean
var ruleEscape string

//go:embed rule_unescape.lean
var ruleUnescape string

//go:embed rule_repeat.lean
var ruleRepeat string

//go:embed rule_valid.lean
var ruleValid string

// A textLibrary proves once what a function of package strings returns. The
// proof of a rule shows that the function in its model is the same, and then
// uses the result in place of the function's loops.
type textLibrary struct {
	packages  []string // of the functions, or nil for package strings
	functions []string
	library   *proofLibrary
	// name is the prefix of its tactics. For each function it also has a command
	// such as link_join, which finds the function in a model.
	name string
}

var textLibraries = []textLibrary{
	{nil, []string{"Join"}, newLibrary("RuleJoin", &ruleJoin, textModule, splitModule), "join"},
	{nil, []string{"Repeat"}, newLibrary("RuleRepeat", &ruleRepeat, textModule, splitModule), "repeat"},
	// Before the next one, because a byte of its result can come from that one.
	{nil, []string{"Replace"}, newLibrary("RuleReplace", &ruleReplace, textModule, splitModule), "replace"},
	// Before the next one too, because a part can come from its result.
	{nil, []string{"Fields"}, newLibrary("RuleFields", &ruleFields, textModule, runeModule, splitModule), "fields"},
	{nil, []string{"ToLower", "ToUpper"}, newLibrary("RuleCase", &ruleCase, runeModule), "case"},
	{[]string{"path", "internal/filepathlite"}, []string{"Clean"}, newLibrary("RulePath", &rulePath, textModule), "path"},
	{[]string{"net/url"}, []string{"escape"}, newLibrary("RuleEscape", &ruleEscape, textModule, splitModule), "escape"},
	{[]string{"net/url"}, []string{"unescape"}, newLibrary("RuleUnescape", &ruleUnescape, textModule, splitModule), "unescape"},
	{[]string{"strings", "unicode/utf8"}, []string{"ValidString", "DecodeLastRuneInString", "ToValidUTF8"}, newLibrary("RuleValid", &ruleValid, runeModule), "valid"},
}

// withTexts adds what is known about the functions of package strings that p
// runs to a proof.
func withTexts(p *core.Program, proof string) string {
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
			imports.WriteString("import " + l.library.name + "\n")
		}
	}
	if len(used) == 0 {
		return proof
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
	return proof
}

// functionNamespaces lists where the model of p has the named function of
// one of the packages, or of package strings if there are none.
func functionNamespaces(p *core.Program, ns string, packages []string, name string) []string {
	var out []string
	for _, c := range functionCopies(p, ns, packages, name) {
		out = append(out, c.namespace)
	}
	return out
}

// A functionCopy is a function in a model.
type functionCopy struct {
	namespace string
	program   *core.Program
}

// functionCopies is functionNamespaces with the functions.
func functionCopies(p *core.Program, ns string, packages []string, name string) []functionCopy {
	if packages == nil {
		packages = []string{"strings"}
	}
	if ns != "" && p.Bits == 64 && slices.Contains(packages, p.Package) && p.Function == name {
		return []functionCopy{{ns[1:], p}}
	}
	var out []functionCopy
	for i, c := range p.Callees {
		out = append(out, functionCopies(c, ns+"."+core.CalleeNamespace(i), packages, name)...)
	}
	return out
}
