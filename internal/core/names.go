package core

import (
	"fmt"
	"maps"
	"regexp"
	"slices"
	"strings"
	"unicode"
)

// Lean keywords and constants that generated models can mention without
// spelling them out in the unit being rendered.
var leanReserved = func() map[string]bool {
	set := make(map[string]bool)
	for _, name := range strings.Fields(`
abbrev and at attribute axiom break by calc case catch class continue decreasing_by def
default deriving do else end example exists export extends False false finally for forall
from fun have hiding if impl import in include inductive infix infixl infixr inferInstance
instance let macro macro_rules match mut mutual namespace nat_lit nofun nomatch
noncomputable none not notation omit opaque open or partial postfix prefix private Prop
protected public renaming return rfl scoped section set_option show some Sort structure
suffices syntax termination_by then theorem True true try Type universe unless unsafe
using variable where while with xor
implementation interpreted program step code run entry start edge drive fuel grow slots
Vergo Machine Storage Contract Proof Agreement validated proved
`) {
		set[name] = true
	}
	return set
}()

var (
	leanIdentifier = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]*$`)
	// The first component of each name. Later components follow a dot and
	// cannot be captured by a binder.
	leanToken    = regexp.MustCompile(`\.?[A-Za-z_][A-Za-z0-9_']*`)
	closedLambda = regexp.MustCompile(`^\(fun (\([^()]*\)|[^(:=]*)`)
)

// goInputs aligns source parameter names with the lowered inputs. It returns
// an empty string where an input has no usable Go name: blank parameters,
// captures, map order witnesses and programs decoded from serialized IR.
func (p *Program) goInputs() []string {
	out := make([]string, len(p.Inputs))
	params := p.locations.params
	at := func(i int, name string) {
		if i < len(out) && name != "_" && leanIdentifier.MatchString(name) {
			out[i] = name
		}
	}
	w := 0
	if p.hasMemory() {
		w = p.MemoryWidth()
	}
	// A memory boundary lists every identity, then every initial snapshot,
	// then the scalar arguments. A single map leaves one padded root.
	roots := len(params) - (len(p.Inputs) - 2*w)
	if roots < 0 || roots > w {
		if w > 0 {
			return out
		}
		roots = 0
	}
	if w == 0 {
		roots = 0
	}
	for i, name := range params {
		if i >= roots {
			at(2*w+i-roots, name)
			continue
		}
		at(w+i, name)
		if name != "_" {
			at(i, name+"_id")
		}
	}
	return out
}

// chooseNames prefers the Go names. A name that the generated text already
// uses for something else gets a trailing underscore, since a binder that
// captured it would silently change the model. The default names are part of
// the established rendering and are known not to collide in place.
func chooseNames(source, defaults []string, taken map[string]bool) []string {
	used := make(map[string]bool, len(defaults))
	out := make([]string, len(defaults))
	for i, name := range source {
		if name == "" {
			name = defaults[i]
		}
		for used[name] || name != defaults[i] && (taken[name] || leanReserved[name]) {
			name += "_"
		}
		used[name] = true
		out[i] = name
	}
	return out
}

func placeholders(n int) []string { return numbered("vergoInput", n) }

// takenNames lists every name in a unit rendered with placeholder inputs.
// A lambda that mentions no input cannot capture one, so its own binders
// remain available. Its free names do not.
func takenNames(text string) map[string]bool {
	taken := make(map[string]bool)
	scan := func(s string, skip map[string]bool) {
		for _, token := range leanToken.FindAllString(s, -1) {
			if token[0] != '.' && !skip[token] {
				taken[token] = true
			}
		}
	}
	for {
		i := strings.Index(text, "(fun ")
		if i < 0 {
			scan(text, nil)
			return taken
		}
		scan(text[:i], nil)
		text = text[i:]
		end := closingParen(text)
		m := closedLambda.FindStringSubmatch(text[:end])
		if m == nil || strings.Contains(text[:end], "vergoInput") {
			// Continue inside the lambda, which can contain closed ones.
			text = text[len("(fun "):]
			continue
		}
		skip := make(map[string]bool)
		bound, _, _ := strings.Cut(strings.Trim(m[1], "()"), ":")
		for _, name := range strings.FieldsFunc(bound, func(r rune) bool { return unicode.IsSpace(r) }) {
			skip[name] = true
		}
		scan(text[len(m[0]):end], skip)
		text = text[end:]
	}
}

func closingParen(s string) int {
	depth := 0
	for i := range len(s) {
		switch s[i] {
		case '(':
			depth++
		case ')':
			if depth--; depth == 0 {
				return i + 1
			}
		}
	}
	return len(s)
}

// rename replaces the input binders everywhere the view records them. The
// legacy scan interface also has padding, which keeps its published names.
func (v *view) rename(inputs []string) {
	names := slices.Clone(v.names)
	for i, name := range inputs {
		names[slices.Index(v.names, v.arguments[i])] = name
	}
	if len(names) > 0 {
		v.budget = strings.ReplaceAll(v.budget, v.names[0]+".length", names[0]+".length")
	}
	v.names, v.arguments = names, slices.Clone(inputs)
	v.bind = bindTypes(names, v.nameTypes)
}

// useGoNames renames one planned unit after rendering it once with
// placeholders to discover the names already in scope.
func (v *view) useGoNames(earlyStep bool, scope []string) error {
	source := v.p.goInputs()
	if !slices.ContainsFunc(source, func(s string) bool { return s != "" }) {
		return nil
	}
	v.goNamed = true
	defaults := v.arguments
	probe := *v
	probe.emitted = RenderInterface{}
	probe.callBindings = maps.Clone(v.callBindings)
	probe.rename(placeholders(len(defaults)))
	text := probe.render(earlyStep)
	if probe.err != nil {
		return probe.err
	}
	taken := takenNames(text)
	for _, name := range scope {
		taken[name] = true
	}
	for _, name := range v.names {
		if !slices.Contains(v.arguments, name) {
			taken[name] = true
		}
	}
	v.rename(chooseNames(source, defaults, taken))
	binders := slices.Clone(v.emitted.Binders)
	for i, name := range v.names {
		binders[i].Name = name
	}
	v.emitted.Binders = binders
	v.emitted.Declaration = v.declaration()
	return nil
}

// loopState names the bound loop state. A Go parameter is often called s, so
// a unit with Go names leaves that one free.
func (v *view) loopState() string {
	if v.goNamed {
		return "loopState"
	}
	return "s"
}

func (v *view) declaration() string {
	bind := v.bind
	if v.p.genericLoop() {
		bind += " (fuel : Nat)"
	}
	return fmt.Sprintf("def implementation%s : %s", bind, v.out)
}
