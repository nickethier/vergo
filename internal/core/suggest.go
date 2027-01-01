package core

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	goformat "go/format"
	"go/parser"
	"go/token"
	"go/types"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/rulename"
	"golang.org/x/tools/go/packages"
)

// Suggestions are first Go rules to write for the functions in a scan.
type Suggestions struct {
	Rules []SuggestedRule
	// Others are more functions that a rule can call, best first, when there
	// is no good guess at a rule for them. There are at most maxOthers.
	Others []SuggestedRule
	// Tried are rules about functions that Vergo cannot model. vergo try can
	// test them and vergo verify cannot prove them yet. They only fill up Rules,
	// so both together have at most as many as the caller asked for.
	Tried []SuggestedRule
	// Covered counts candidates that a Go rule already calls, and
	// CoveredBlocked functions that Vergo cannot model.
	Covered, CoveredBlocked int
	// Unloaded lists packages whose tests do not load, so that no rule in them
	// can be checked.
	Unloaded []string
}

// SuggestedRule is a Go rule, which Vergo can model unless it is in
// Suggestions.Tried. It is a guess at what the
// function should do, and nobody has tested or proved it.
type SuggestedRule struct {
	Package  string
	Selector string
	Location Location
	// Name and Source are the rule. Imports lists the packages it needs.
	Name    string
	Source  string
	Imports []string
}

const maxOthers = 5

// Suggest picks up to limit candidates of a scan that are most worth a rule,
// best first, and writes a rule for each. Apart from those in Tried, it returns
// only rules that Rules would report as ready. It does not run Lean or any
// package code.
func Suggest(dir string, report DiscoveryReport, limit int) (result Suggestions, err error) {
	// golang.org/x/tools can panic while it builds SSA. Suggestions are extra,
	// so the scan must survive that.
	defer func() {
		if r := recover(); r != nil {
			result, err = Suggestions{}, fmt.Errorf("suggest rules: %v", r)
		}
	}()
	candidates := map[string]DiscoveredSymbol{}
	var patterns []string
	for _, p := range report.Packages {
		for _, s := range p.Symbols {
			if s.Status == discoveryCandidate || s.Status == discoveryBlocked && !s.Generated {
				candidates[s.QualifiedName] = s
				if !slices.Contains(patterns, p.Package) {
					patterns = append(patterns, p.Package)
				}
			}
		}
	}
	if len(patterns) == 0 {
		return result, nil
	}
	cfg := packageConfig(dir)
	cleanup, err := protectModuleMetadata(&cfg)
	if err != nil {
		return result, err
	}
	defer cleanup()
	cfg.Tests = true
	cfg.Mode = packages.LoadAllSyntax | packages.NeedForTest
	ps, err := loadPackages(&cfg, patterns...)
	if err != nil {
		return result, fmt.Errorf("load Go packages: %w", err)
	}

	covered := map[string]bool{}
	chosen := map[string]*packages.Package{}
	for _, p := range ps {
		if p.ForTest != "" {
			coveredByRules(p, covered)
		}
		// Rules live next to the package's own tests, so prefer that variant.
		if p.ForTest == p.PkgPath || p.ID == p.PkgPath && chosen[p.PkgPath] == nil {
			chosen[p.PkgPath] = p
		}
	}
	var drafts, tried []*draft
	for _, pattern := range patterns {
		p := chosen[pattern]
		if p == nil || len(packageIssues(dir, p)) != 0 {
			result.Unloaded = append(result.Unloaded, pattern)
			continue
		}
		for _, file := range p.Syntax {
			if ast.IsGenerated(file) {
				continue
			}
			for _, node := range file.Decls {
				decl, ok := node.(*ast.FuncDecl)
				if !ok || decl.Body == nil {
					continue
				}
				fn, ok := p.TypesInfo.Defs[decl.Name].(*types.Func)
				if !ok {
					continue
				}
				symbol, ok := candidates[fn.FullName()]
				if !ok {
					continue
				}
				blocked := symbol.Status == discoveryBlocked
				switch {
				case covered[fn.FullName()] && blocked:
					result.CoveredBlocked++
				case covered[fn.FullName()]:
					result.Covered++
				case blocked:
					tried = append(tried, draftRules(p, fn, decl, symbol)...)
				default:
					drafts = append(drafts, draftRules(p, fn, decl, symbol)...)
				}
			}
		}
	}
	// Type check each draft as if it were one more test file.
	drafts = slices.DeleteFunc(drafts, func(d *draft) bool { return !d.check() })
	slices.SortStableFunc(drafts, compareDrafts)

	_, src := allPackages(ps)
	known := sourcesOf(ps, cfg)
	built := map[*packages.Package]bool{}
	used := map[string]bool{}
	for _, d := range drafts {
		list, limit := &result.Rules, limit
		if d.weak {
			list, limit = &result.Others, maxOthers
		}
		if len(*list) == limit || used[d.symbol.QualifiedName] {
			continue
		}
		pkg := src[slices.Index(ps, d.pkg)]
		if pkg == nil {
			continue
		}
		if !built[d.pkg] {
			pkg.Build()
			built[d.pkg] = true
		}
		f := pkg.Func(d.name)
		if f == nil {
			return Suggestions{}, errors.New("no SSA function for " + d.name)
		}
		if prog, err := modelRule(known, f, d.pkg.TypesSizes); err != nil || panicsEasily(prog) {
			continue
		}
		used[d.symbol.QualifiedName] = true
		*list = append(*list, d.suggested())
	}
	result.Tried = suggestTried(ps, tried, limit-len(result.Rules))
	return result, nil
}

func (d *draft) suggested() SuggestedRule {
	return SuggestedRule{
		Package: d.pkg.PkgPath, Selector: d.symbol.Selector, Location: d.symbol.Location,
		Name: d.name, Source: d.source, Imports: d.imports,
	}
}

// panicsEasily reports whether a rule panics for a small input, such as an
// empty string or -1. The function then needs something of its input that only
// its author can say. This runs the model, not the package.
func panicsEasily(rule *Program) bool {
	samples := make([][]Value, len(rule.Inputs))
	for i, t := range rule.Inputs {
		samples[i] = rule.smallValues(t)
	}
	for n := range 500 {
		args := make([]Value, len(samples))
		for i, values := range samples {
			args[i] = values[n%len(values)]
			n /= len(values)
		}
		if n > 0 {
			break // every combination was tried
		}
		if out, err := ExecuteFuel(rule, args, 1000); err == nil && out.Status == Panicked {
			return true
		}
	}
	return false
}

// smallValues returns a few values of type t, the zero value first.
func (p *Program) smallValues(t string) []Value {
	values := []Value{p.zeroOf(t)}
	if c, ok := collectionType(t); ok && c.length < 0 {
		return append(values, Value{Slice: []uint64{'0'}}, Value{Slice: []uint64{1, 1}})
	}
	for _, x := range []uint64{1, ^uint64(0)} {
		if v := (Value{Word: x}); p.validArgument(p.resolveType(t), v) {
			values = append(values, v)
		}
	}
	return values
}

// coveredByRules records the functions that the rules in p mention.
func coveredByRules(p *packages.Package, covered map[string]bool) {
	for _, file := range p.Syntax {
		if !strings.HasSuffix(p.Fset.PositionFor(file.Package, false).Filename, "_test.go") {
			continue
		}
		for _, node := range file.Decls {
			decl, ok := node.(*ast.FuncDecl)
			if !ok || decl.Recv != nil || !rulename.Match(decl.Name.Name) {
				continue
			}
			ast.Inspect(decl, func(n ast.Node) bool {
				if id, ok := n.(*ast.Ident); ok {
					if fn, ok := p.TypesInfo.Uses[id].(*types.Func); ok {
						covered[fn.FullName()] = true
					}
				}
				return true
			})
		}
	}
}

// draft is a rule that has not been checked yet.
type draft struct {
	pkg     *packages.Package
	fn      *types.Func
	symbol  DiscoveredSymbol
	score   int
	name    string
	source  string
	imports []string
	// weak marks a rule that is good enough to test whether a rule can call
	// the function, but too poor a guess to show.
	weak bool
}

// check adds the draft to its package if it compiles there.
func (d *draft) check() bool {
	if d.pkg.Types.Scope().Lookup(d.name) != nil {
		return false
	}
	var text strings.Builder
	fmt.Fprintf(&text, "package %s\n", d.pkg.Name)
	for _, name := range d.imports {
		fmt.Fprintf(&text, "import %q\n", name)
	}
	text.WriteString(d.source)
	file, err := parser.ParseFile(d.pkg.Fset, d.name+"_test.go", text.String(), parser.SkipObjectResolution)
	if err != nil {
		return false
	}
	conf := types.Config{
		Sizes: d.pkg.TypesSizes,
		Importer: importerFunc(func(name string) (*types.Package, error) {
			for _, imported := range d.pkg.Types.Imports() {
				if imported.Path() == name {
					return imported, nil
				}
			}
			return nil, fmt.Errorf("%s does not import %s", d.pkg.PkgPath, name)
		}),
	}
	if err := types.NewChecker(&conf, d.pkg.Fset, d.pkg.Types, d.pkg.TypesInfo).Files([]*ast.File{file}); err != nil {
		return false
	}
	d.pkg.Syntax = append(d.pkg.Syntax, file)
	return true
}

type importerFunc func(string) (*types.Package, error)

func (f importerFunc) Import(name string) (*types.Package, error) { return f(name) }

// bodyFacts are the parts of a function that make a rule about it useful.
type bodyFacts struct {
	decisions int  // branches and conditions
	wraps     bool // integer arithmetic that can wrap around
	panics    bool // an index, slice or division that depends on the input
	explicit  bool // a call to panic
	// negates is set by operations that often make a negative result on
	// purpose, such as a hash, a decoder or a "not found" constant.
	negates bool
	// checksSign is set by a comparison with 0, so the function seems to
	// handle negative inputs itself.
	checksSign bool
}

func inspectBody(info *types.Info, body ast.Node) bodyFacts {
	var facts bodyFacts
	arithmetic := func(op token.Token, x, y ast.Expr) {
		t := info.TypeOf(x)
		if t == nil {
			return
		}
		if b, ok := t.Underlying().(*types.Basic); !ok || b.Info()&types.IsInteger == 0 {
			return
		}
		switch op {
		case token.XOR, token.SHL, token.SHR, token.AND_NOT, token.XOR_ASSIGN, token.SHL_ASSIGN, token.SHR_ASSIGN, token.AND_NOT_ASSIGN:
			facts.negates = true
		}
		switch op {
		case token.ADD, token.SUB, token.MUL, token.SHL, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.SHL_ASSIGN:
			facts.wraps = true
		case token.QUO, token.REM, token.QUO_ASSIGN, token.REM_ASSIGN:
			facts.panics = facts.panics || info.Types[y].Value == nil
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.IfStmt, *ast.ForStmt, *ast.RangeStmt:
			facts.decisions++
		case *ast.CaseClause:
			facts.decisions += len(n.List)
		case *ast.ReturnStmt:
			for _, x := range n.Results {
				if v := info.Types[x].Value; v != nil && v.Kind() == constant.Int && constant.Sign(v) < 0 {
					facts.negates = true
				}
			}
		case *ast.BinaryExpr:
			if info.Types[n].Value != nil {
				return false
			}
			if v := info.Types[n.Y].Value; v != nil && v.Kind() == constant.Int && constant.Sign(v) == 0 {
				switch n.Op {
				case token.LSS, token.LEQ, token.GTR, token.GEQ:
					facts.checksSign = true
				}
			}
			switch n.Op {
			case token.LAND, token.LOR, token.EQL, token.NEQ, token.LSS, token.LEQ, token.GTR, token.GEQ:
				facts.decisions++
			}
			arithmetic(n.Op, n, n.Y)
		case *ast.UnaryExpr:
			if n.Op == token.XOR || n.Op == token.SUB && info.Types[n].Value == nil {
				facts.negates = true
			}
			if n.Op == token.SUB && info.Types[n].Value == nil {
				arithmetic(token.SUB, n, n.X)
			}
		case *ast.AssignStmt:
			if len(n.Lhs) == 1 && len(n.Rhs) == 1 {
				arithmetic(n.Tok, n.Lhs[0], n.Rhs[0])
			}
		case *ast.IndexExpr:
			if t := info.TypeOf(n.X); t != nil && !info.Types[n.X].IsType() {
				switch u := t.Underlying().(type) {
				case *types.Slice:
					facts.panics = true
				case *types.Array:
					facts.panics = facts.panics || info.Types[n.Index].Value == nil
				case *types.Basic:
					facts.panics = facts.panics || u.Info()&types.IsString != 0
				}
			}
		case *ast.SliceExpr:
			facts.panics = true
		case *ast.CallExpr:
			// A conversion from an unsigned number can turn into a negative one.
			if to := info.Types[n.Fun]; to.IsType() && len(n.Args) == 1 && info.Types[n].Value == nil && isSigned(to.Type) && isUnsigned(info.TypeOf(n.Args[0])) {
				facts.negates = true
			}
			if id, ok := ast.Unparen(n.Fun).(*ast.Ident); ok {
				if b, ok := info.Uses[id].(*types.Builtin); ok && b.Name() == "panic" {
					facts.explicit = true
				}
			}
		}
		return true
	})
	return facts
}

// ruleInput is one input of a drafted rule.
type ruleInput struct {
	name string
	typ  types.Type
}

// drafter writes rules about one function.
type drafter struct {
	pkg      *packages.Package
	fn       *types.Func
	symbol   DiscoveredSymbol
	score    int
	inputs   []ruleInput
	params   []ruleInput // inputs without the receiver
	call     string
	reserved map[string]bool
	drafts   []*draft
	blocked  bool // Vergo cannot model the function
}

// draftRules proposes rules about a function, or none if a rule would say
// little about it.
func draftRules(p *packages.Package, fn *types.Func, decl *ast.FuncDecl, symbol DiscoveredSymbol) []*draft {
	sig := fn.Signature()
	if sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0 || sig.Results().Len() == 0 {
		return nil
	}
	if symbol.Status == discoveryBlocked && strings.Contains(p.PkgPath, "mock") {
		return nil // stands in for real code in tests
	}
	facts := inspectBody(p.TypesInfo, decl.Body)
	if facts.decisions == 0 && !facts.wraps && !facts.panics {
		return nil // a getter, a setter or a constant
	}
	d := &drafter{pkg: p, fn: fn, symbol: symbol, blocked: symbol.Status == discoveryBlocked, reserved: map[string]bool{"true": true, "nil": true}}
	if !d.bind(sig) {
		return nil
	}
	d.score = 2 * min(facts.decisions, 4)
	if facts.wraps {
		d.score += 3
	}
	if fn.Exported() {
		d.score += 2
	}
	if len(d.inputs) > 1 {
		d.score++
	}
	if len(d.inputs) == 1 && isCharacter(d.inputs[0].typ) {
		d.score -= 3 // one of a set of small character classes, as a rule
	}
	if strings.Contains(p.PkgPath, "test") {
		d.score -= 6
	}

	results := sig.Results()
	last := results.At(results.Len() - 1).Type()
	switch name := strings.ToLower(fn.Name()); {
	case d.relates("compare", "cmp") && isSigned(last):
		d.add(4, "Antisymmetric", "Swapping the arguments flips the sign of the result.", "return %s == -%s", d.call, d.swapped())
		return d.drafts
	case d.relates("less", "before", "after") && isBool(last):
		d.add(4, "OneWay", "Two values never both come before each other.", "return !%s || !%s", d.call, d.swapped())
		return d.drafts
	case d.relates("equal") && isBool(last):
		d.add(4, "Symmetric", "The order of the arguments does not matter.", "return %s == %s", d.call, d.swapped())
		return d.drafts
	case strings.HasPrefix(name, "abs") && results.Len() == 1 && isSigned(last):
		d.add(4, "NotNegative", "The result is never negative.", "return %s >= 0", d.call)
		return d.drafts
	}
	if facts.panics && !facts.explicit {
		claim, guard := "No input makes "+fn.Name()+" panic.", ""
		if !facts.checksSign {
			guard = d.notCovered()
		}
		if guard != "" {
			claim = "Unless an input is negative, " + fn.Name() + " does not panic."
		}
		d.add(4, "NeverPanics", claim, "%s", guard+d.call+"\nreturn true")
	}
	switch {
	case results.Len() > 1 && (isBool(last) || isError(last)):
		d.failure(results)
	case results.Len() == 1 && (isBool(last) || isError(last)):
		d.rejects(isError(last))
	default:
		d.declaredResult(results)
		before := len(d.drafts)
		d.notNegative(results)
		if facts.negates || d.hidesSign() {
			for _, guess := range d.drafts[before:] {
				guess.weak = true
			}
		}
		if len(d.inputs) == 1 && results.Len() == 1 && sig.Recv() == nil && types.Identical(d.inputs[0].typ, last) && types.Comparable(last) {
			d.add(1, "Settles", "Applying "+fn.Name()+" twice is the same as applying it once.",
				"once := %s\nreturn %s(once) == once", d.call, fn.Name())
		}
	}
	return d.drafts
}

// bind names the inputs of the rule. It fails if vergo try could not generate
// one of them.
func (d *drafter) bind(sig *types.Signature) bool {
	vars := slices.Collect(sig.Params().Variables())
	if recv := sig.Recv(); recv != nil {
		vars = slices.Insert(vars, 0, recv)
	} else {
		d.reserved[d.fn.Name()] = true
	}
	for i, v := range vars {
		typ := types.Unalias(v.Type())
		if ptr, ok := typ.(*types.Pointer); ok && i == 0 && sig.Recv() != nil {
			typ = types.Unalias(ptr.Elem())
		}
		if !d.generated(typ, nil) && !d.blocked || d.blocked && !d.plain(typ, nil) {
			return false
		}
		d.inputs = append(d.inputs, ruleInput{typ: typ})
		d.reserve(typ)
	}
	for i, v := range vars {
		name := v.Name()
		if name == "" || name == "_" {
			name = string(rune('a' + i%26))
		}
		d.inputs[i].name = d.unique(name)
	}
	d.params = d.inputs
	d.call = d.fn.Name()
	if sig.Recv() != nil {
		d.params = d.inputs[1:]
		d.call = d.inputs[0].name + "." + d.call
	}
	names := make([]string, len(d.params))
	for i, p := range d.params {
		names[i] = p.name
	}
	d.call += "(" + strings.Join(names, ", ")
	if sig.Variadic() {
		d.call += "..."
	}
	d.call += ")"
	return true
}

// generated reports whether vergo try can make values of type t.
func (d *drafter) generated(t types.Type, seen []types.Type) bool {
	if slices.Contains(seen, t) {
		return false
	}
	seen = append(seen, t)
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsBoolean|types.IsNumeric|types.IsString) != 0 && u.Info()&types.IsComplex == 0
	case *types.Array:
		return d.generated(u.Elem(), seen)
	case *types.Slice:
		return d.generated(u.Elem(), seen)
	case *types.Struct:
		if _, ok := types.Unalias(t).(*types.Named); !ok {
			return false
		}
		for f := range u.Fields() {
			// It leaves a field at zero when it cannot make one.
			if !f.Exported() && f.Pkg() != d.pkg.Types {
				return false
			}
		}
		return true
	}
	return false
}

// reserve keeps inputs from hiding a type that the rule may mention.
func (d *drafter) reserve(t types.Type) {
	if named, ok := types.Unalias(t).(*types.Named); ok {
		d.reserved[named.Obj().Name()] = true
		if pkg := named.Obj().Pkg(); pkg != nil && pkg != d.pkg.Types {
			d.reserved[pkg.Name()] = true
		}
	}
	for _, c := range d.constants(t) {
		d.reserved[c] = true
	}
}

func (d *drafter) unique(name string) string {
	for d.reserved[name] {
		name += "Arg"
	}
	d.reserved[name] = true
	return name
}

func (d *drafter) typeName(t types.Type) string {
	return types.TypeString(t, func(p *types.Package) string {
		if p == d.pkg.Types {
			return ""
		}
		return p.Name()
	})
}

// declared lists the distinct constants of a named integer or string type.
func (d *drafter) declared(t types.Type) []*types.Const {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok || named.Obj().Pkg() == nil {
		return nil
	}
	if b, ok := named.Underlying().(*types.Basic); !ok || b.Info()&(types.IsInteger|types.IsString) == 0 {
		return nil
	}
	pkg := named.Obj().Pkg()
	var found []*types.Const
	seen := map[string]bool{}
	for _, name := range pkg.Scope().Names() {
		c, ok := pkg.Scope().Lookup(name).(*types.Const)
		if !ok || !types.Identical(c.Type(), t) || pkg != d.pkg.Types && !c.Exported() || seen[c.Val().ExactString()] {
			continue
		}
		seen[c.Val().ExactString()] = true
		found = append(found, c)
	}
	slices.SortFunc(found, func(a, b *types.Const) int { return cmp.Compare(a.Pos(), b.Pos()) })
	return found
}

// constants names the declared values of a type, if they look like the
// complete set of its values.
func (d *drafter) constants(t types.Type) []string {
	found := d.declared(t)
	if len(found) < 2 || len(found) > 8 || isDuration(t) {
		return nil
	}
	// Flags are combined, so their constants are only some of the values.
	flags := map[string]bool{}
	for _, c := range found {
		flags[c.Val().ExactString()] = true
	}
	if flags["1"] && flags["2"] && flags["4"] && !flags["3"] {
		return nil
	}
	names := make([]string, len(found))
	for i, c := range found {
		names[i] = c.Name()
		if pkg := c.Pkg(); pkg != d.pkg.Types {
			names[i] = pkg.Name() + "." + names[i]
		}
	}
	return names
}

// zero writes the zero value of a comparable type.
func (d *drafter) zero(t types.Type) string {
	if d.blocked {
		switch t.Underlying().(type) {
		case *types.Pointer, *types.Slice, *types.Map:
			return "nil"
		}
	}
	if !types.Comparable(t) {
		return ""
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch {
		case u.Info()&types.IsString != 0:
			return `""`
		case u.Info()&types.IsNumeric != 0:
			return "0"
		}
	case *types.Struct, *types.Array:
		return "(" + d.typeName(t) + "{})"
	}
	return ""
}

// relates reports whether the function takes two values of one type and its
// name contains one of the words.
func (d *drafter) relates(words ...string) bool {
	name := strings.ToLower(d.fn.Name())
	return len(d.inputs) == 2 && !d.fn.Signature().Variadic() && types.Identical(d.inputs[0].typ, d.inputs[1].typ) && d.fn.Signature().Results().Len() == 1 &&
		slices.ContainsFunc(words, func(w string) bool { return strings.Contains(name, w) })
}

func (d *drafter) swapped() string {
	a, b := d.inputs[0].name, d.inputs[1].name
	if d.fn.Signature().Recv() != nil {
		return fmt.Sprintf("%s.%s(%s)", b, d.fn.Name(), a)
	}
	return fmt.Sprintf("%s(%s, %s)", d.fn.Name(), b, a)
}

// rejects drafts rules about inputs that a check must turn down.
func (d *drafter) rejects(isErr bool) {
	reject := "!" + d.call
	if isErr {
		reject = d.call + " != nil"
	}
	params := d.params
	if len(params) == 0 {
		params = d.inputs
	}
	for _, in := range params {
		if names := d.constants(in.typ); names != nil {
			d.add(4, "RejectsUnknown"+exportedName(in.name), fmt.Sprintf("A %s that is not one of the declared values is never accepted.", d.typeName(in.typ)),
				"switch %s {\ncase %s:\nreturn true // this rule is about other values\n}\nreturn %s", in.name, strings.Join(names, ", "), reject)
			break
		}
	}
	for _, in := range params {
		// A rule that leaves out nil pointers cannot be about them.
		if _, ptr := in.typ.Underlying().(*types.Pointer); ptr {
			continue
		}
		if zero := d.zero(in.typ); zero != "" {
			kind, what := "Empty", "An empty "+in.name
			switch in.typ.Underlying().(type) {
			case *types.Struct, *types.Array:
				what = "An empty " + d.typeName(in.typ)
			default:
				if zero == "0" {
					kind, what = "Zero", "A zero "+in.name
				}
			}
			given := in.name + " != " + zero
			if zero == "nil" { // a list or a map
				given = "len(" + in.name + ") != 0"
			}
			d.add(0, "Rejects"+kind+exportedName(in.name), what+" is never accepted.", "return %s || %s", given, reject)
			// Many predicates are true for a zero value. Only a check that
			// decides what to accept is likely to refuse it.
			d.drafts[len(d.drafts)-1].weak = !isErr && !decides(d.fn.Name())
			break
		}
	}
}

// failure drafts a rule about the other results of a function that reports
// failure in its last one.
func (d *drafter) failure(results *types.Tuple) {
	names := make([]string, results.Len())
	last := len(names) - 1
	status := "ok"
	if isError(results.At(last).Type()) {
		status = "err"
	}
	var checks []string
	unchanged := true
	for i := range last {
		v := results.At(i)
		name := v.Name()
		if name == "" || name == "_" {
			name = "result"
		}
		names[i] = d.unique(name)
		want := d.zero(v.Type())
		// A function that returns an updated copy of an input returns the
		// original when it fails.
		same := slices.IndexFunc(d.inputs, func(in ruleInput) bool {
			_, named := types.Unalias(in.typ).(*types.Named)
			return named && types.Identical(in.typ, v.Type())
		})
		if same >= 0 && types.Comparable(v.Type()) {
			want = d.inputs[same].name
		} else {
			unchanged = false
		}
		if want == "" {
			return
		}
		checks = append(checks, names[i]+" == "+want)
	}
	names[last] = d.unique(status)
	done := names[last]
	if status == "err" {
		done += " == nil"
	}
	check := strings.Join(checks, " && ")
	if len(checks) > 1 {
		check = "(" + check + ")"
	}
	suffix, claim := "FailureReturnsZero", "When "+d.fn.Name()+" fails, its other results are zero."
	if unchanged {
		suffix, claim = "FailureChangesNothing", "When "+d.fn.Name()+" fails, nothing changes."
	}
	d.add(3, suffix, claim, "%s := %s\nreturn %s || %s", strings.Join(names, ", "), d.call, done, check)
}

func (d *drafter) declaredResult(results *types.Tuple) {
	if results.Len() != 1 {
		return
	}
	if names := d.constants(results.At(0).Type()); names != nil {
		d.add(3, "ReturnsDeclaredValue", "The result is always one of the declared values.",
			"switch %s {\ncase %s:\nreturn true\n}\nreturn false", d.call, strings.Join(names, ", "))
	}
}

func (d *drafter) notNegative(results *types.Tuple) {
	var names, checks []string
	for i := range results.Len() {
		v := results.At(i)
		if !isSigned(v.Type()) || len(d.declared(v.Type())) > 1 && !isDuration(v.Type()) {
			return
		}
		name := v.Name()
		if name == "" || name == "_" {
			name = "result"
		}
		names = append(names, d.unique(name))
		checks = append(checks, names[i]+" >= 0")
	}
	claim, guard := "The result is never negative.", d.notCovered()
	if guard != "" {
		claim = "If no input is negative, neither is the result."
	}
	body := fmt.Sprintf("%s := %s\nreturn %s", strings.Join(names, ", "), d.call, strings.Join(checks, " && "))
	if len(names) == 1 {
		body = "return " + d.call + " >= 0"
	}
	d.add(2, "NotNegative", claim, "%s", guard+body)
}

// hidesSign reports whether an input holds signed integers that notCovered
// does not look at, such as a struct field or the elements of a slice.
func (d *drafter) hidesSign() bool {
	var holds func(t types.Type) bool
	holds = func(t types.Type) bool {
		switch u := t.Underlying().(type) {
		case *types.Slice:
			return holds(u.Elem())
		case *types.Array:
			return holds(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if holds(f.Type()) {
					return true
				}
			}
		}
		return isSigned(t)
	}
	return slices.ContainsFunc(d.inputs, func(in ruleInput) bool {
		_, basic := in.typ.Underlying().(*types.Basic)
		return holds(in.typ) && !(basic && slices.Contains(d.params, in) && !isCharacter(in.typ))
	})
}

// notCovered writes the condition that leaves negative inputs out of a rule.
func (d *drafter) notCovered() string {
	var negative []string
	for _, in := range d.params {
		if isSigned(in.typ) && !isCharacter(in.typ) {
			negative = append(negative, in.name+" < 0")
		}
	}
	if len(negative) == 0 {
		return ""
	}
	return "if " + strings.Join(negative, " || ") + " {\nreturn true // not covered by this rule\n}\n"
}

// add drafts one rule. claim is its comment and format its body.
func (d *drafter) add(bonus int, suffix, claim, format string, args ...any) {
	var params strings.Builder
	for i, in := range d.inputs {
		if i != 0 {
			params.WriteString(", ")
		}
		params.WriteString(in.name)
		if i+1 == len(d.inputs) || !types.Identical(in.typ, d.inputs[i+1].typ) {
			params.WriteString(" " + d.typeName(in.typ))
		}
	}
	body := d.notNil() + fmt.Sprintf(format, args...)
	name := "Rule"
	for part := range strings.SplitSeq(d.symbol.Selector, ".") {
		name += exportedName(part)
	}
	name += suffix
	source, err := goformat.Source(fmt.Appendf(nil, "// %s\nfunc %s(%s) bool {\n%s\n}\n", claim, name, params.String(), body))
	if err != nil {
		return
	}
	var imports []string
	for _, p := range d.pkg.Types.Imports() {
		if regexp.MustCompile(`\b` + p.Name() + `\.`).MatchString(params.String() + "\n" + body) {
			imports = append(imports, p.Path())
		}
	}
	d.drafts = append(d.drafts, &draft{
		pkg: d.pkg, fn: d.fn, symbol: d.symbol, score: d.score + bonus, name: name, source: string(source), imports: imports,
	})
}

// decides reports whether a name reads like a decision to accept something.
func decides(name string) bool {
	name = strings.ToLower(name)
	return slices.ContainsFunc([]string{"can", "allow", "may"}, func(w string) bool { return strings.HasPrefix(name, w) }) ||
		slices.ContainsFunc([]string{"valid", "accept", "permit", "authorize", "eligible"}, func(w string) bool { return strings.Contains(name, w) })
}

func exportedName(s string) string { return strings.ToUpper(s[:1]) + s[1:] }

func isCharacter(t types.Type) bool {
	return types.Identical(t, types.Typ[types.Uint8]) || types.Identical(t, types.Typ[types.Int32])
}

func isBool(t types.Type) bool { return types.Identical(t, types.Typ[types.Bool]) }

// isDuration singles out the named type whose constants are units.
func isDuration(t types.Type) bool { return types.TypeString(t, nil) == "time.Duration" }

func isUnsigned(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsUnsigned != 0
}

func isSigned(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsInteger != 0 && b.Info()&types.IsUnsigned == 0
}
