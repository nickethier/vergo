package core

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"regexp"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/rulename"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/types/typeutil"
)

// RuleReport lists the Go rules found in a set of packages.
type RuleReport struct {
	Rules  []Rule           `json:"rules"`
	Errors []DiscoveryIssue `json:"errors,omitempty"`
}

// Rule is a function named RuleXxx in a _test.go file. It takes the inputs to
// cover and returns true when the rule holds for them.
type Rule struct {
	Package   string   `json:"package"`
	Name      string   `json:"name"`
	Signature string   `json:"signature"`
	Location  Location `json:"location"`
	// Status is ready, blocked (Vergo cannot model the rule yet) or invalid
	// (the function does not have the form of a rule).
	Status string          `json:"status"`
	Issue  *DiscoveryIssue `json:"issue,omitempty"`
	// Blockers lists everything that blocks the rule, if RuleBlockers made the
	// report. Complete says that the compiler accepts the rule without the code
	// that Blockers lists.
	Blockers []Blocker `json:"blockers,omitempty"`
	Complete bool      `json:"blockers_complete,omitempty"`

	// Inputs names the parameters, with "_" for one that has no name.
	Inputs []string `json:"-"`
	// Tested is the import path of the package under test and PackageName is
	// the package clause of the rule's file.
	Tested      string `json:"-"`
	PackageName string `json:"-"`
	// CallsCode says whether the rule calls a function at all. Wraps is the
	// first addition, multiplication or left shift of integers written in the
	// rule itself, where a result can wrap around.
	CallsCode bool      `json:"-"`
	Wraps     *Location `json:"-"`
	// EarlyReturns are the places where the rule returns true without reaching
	// its end, usually because it does not cover the input.
	EarlyReturns []EarlyReturn `json:"-"`
	// Held names types that an interface in the inputs can hold.
	Held HeldTypes `json:"-"`
	// Near holds the constants in the rule and in the code that it can reach
	// within the package under test.
	Near Constants `json:"-"`
	// Program is the model source of a ready rule.
	Program *Program `json:"-"`
}

// EarlyReturn is a "return true" before the end of a rule. Offset is the byte
// offset of its true in the file.
type EarlyReturn struct {
	Location Location
	Offset   int
}

const (
	RuleReady   = "ready"
	RuleBlocked = "blocked"
	RuleInvalid = "invalid"
)

// Rules finds the rules in the packages matching patterns and checks that each
// one can be modeled in the active Go build context. A nil run selects all
// rules. Rules does not run Lean or any package code.
func Rules(dir string, run *regexp.Regexp, patterns ...string) (RuleReport, error) {
	report, _, err := findRules(dir, run, modelRules, patterns)
	return report, err
}

// RuleBlockers is Rules with every blocker listed for each blocked rule.
func RuleBlockers(dir string, run *regexp.Regexp, patterns ...string) (RuleReport, error) {
	report, _, err := findRules(dir, run, listBlockers, patterns)
	return report, err
}

// ruleWork is how much findRules finds out about each rule.
type ruleWork int

const (
	onlyFind ruleWork = iota
	modelRules
	listBlockers
)

// FindRules finds the rules without checking that they can be modeled, so a
// well-formed rule has an empty status. It also returns the constants that
// appear in each package under test, keyed by import path.
func FindRules(dir string, run *regexp.Regexp, patterns ...string) (RuleReport, map[string]*Constants, error) {
	return findRules(dir, run, onlyFind, patterns)
}

// LoadRules is Rules with the constants that FindRules returns.
func LoadRules(dir string, run *regexp.Regexp, patterns ...string) (RuleReport, map[string]*Constants, error) {
	return findRules(dir, run, modelRules, patterns)
}

func findRules(dir string, run *regexp.Regexp, work ruleWork, patterns []string) (RuleReport, map[string]*Constants, error) {
	report := RuleReport{Rules: []Rule{}}
	constants := map[string]*Constants{}
	fail := func(err error) (RuleReport, map[string]*Constants, error) {
		report.Errors = append(report.Errors, loadIssue(dir, "", "", err.Error()))
		return report, nil, err
	}
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	cfg := packageConfig(dir)
	cleanup, err := protectModuleMetadata(&cfg)
	if err != nil {
		return fail(err)
	}
	defer cleanup()
	patterns = workspacePatterns(cfg, patterns)
	cfg.Tests = true
	cfg.Mode = packages.LoadSyntax | packages.NeedForTest
	ps, err := loadPackages(&cfg, patterns...)
	if err != nil {
		return fail(fmt.Errorf("load Go packages: %w", err))
	}
	if len(ps) == 0 {
		return fail(emptyDiscoveryError(cfg, patterns))
	}
	var probe []string
	for _, p := range ps {
		issues := packageIssues(dir, p)
		if p.ForTest == "" {
			// Only test variants hold rules. A package without tests has no
			// variant, so report its load errors here.
			if !strings.HasSuffix(p.ID, ".test") {
				report.addErrors(issues)
			}
			continue
		}
		if len(issues) != 0 {
			report.addErrors(issues)
			continue
		}
		rules := packageRules(dir, p, run)
		if len(rules) != 0 {
			if constants[p.ForTest] == nil {
				constants[p.ForTest] = &Constants{}
			}
			// The tests in an external _test package do not hold the code.
			for _, q := range ps {
				if q == p || q.PkgPath == p.ForTest && len(q.Errors) == 0 {
					constants[p.ForTest].collect(q)
				}
			}
			findNear(p, ps, rules)
		}
		held := heldTypes(p, ps)
		for _, rule := range rules {
			rule.Held = held
			report.Rules = append(report.Rules, rule)
			if rule.Status == "" && !slices.Contains(probe, p.ForTest) {
				probe = append(probe, p.ForTest)
			}
		}
	}
	if work != onlyFind && len(probe) != 0 {
		if err := report.probe(cfg, probe, work == listBlockers); err != nil {
			return fail(err)
		}
	}
	slices.SortFunc(report.Rules, func(a, b Rule) int {
		return cmp.Or(cmp.Compare(a.Package, b.Package), compareLocations(a.Location, b.Location))
	})
	if len(report.Errors) != 0 {
		return report, constants, errors.New("failed to load Go packages")
	}
	return report, constants, nil
}

// Constants are literal and named constant values from source, which often
// mark the boundaries of a decision.
type Constants struct {
	Ints    []uint64 // two's complement for negative values
	Floats  []float64
	Strings []string // also characters such as ':'
}

const maxConstants = 256

// HeldTypes lists types and errors for the interfaces in the inputs of the
// rules of one package, as Go source for a file in that package.
type HeldTypes struct {
	Imports   map[string]string // import path to the name that the source uses
	LookedFor []string          // types in type assertions, type switches and errors.As
	Declared  []string          // types with methods of the package under test
	Fakes     []Fake            // interfaces for which vergo try can write a type
	Errors    []HeldError       // error variables that the package under test mentions
	Wrappers  []string          // types that a oneof field of a Protobuf message holds
	Enums     []HeldEnum        // enums in Protobuf messages
}

// HeldError is a package-level variable of type error.
type HeldError struct {
	Source                  string // names the variable in the file
	Path, PackageName, Name string
}

// ruleInputs keeps the package-wide pool of types stable across -run filters.
// Scope.Names gives a deterministic order and excludes methods.
func ruleInputs(p *packages.Package) []types.Type {
	var inputs []types.Type
	scope := p.Types.Scope()
	for _, name := range scope.Names() {
		f, ok := scope.Lookup(name).(*types.Func)
		if !ok || !rulename.Match(name) || !strings.HasSuffix(p.Fset.PositionFor(f.Pos(), false).Filename, "_test.go") {
			continue
		}
		for v := range f.Signature().Params().Variables() {
			inputs = append(inputs, v.Type())
		}
	}
	return inputs
}

// heldTypes collects the types for the rules in p from all variants of the
// package under test. The source can only name what a file in p could import.
func heldTypes(p *packages.Package, all []*packages.Package) HeldTypes {
	held := HeldTypes{Imports: map[string]string{}}
	names := map[string]string{} // of the imports
	looked, declared := map[string]bool{}, map[string]bool{}
	found := map[string]HeldError{}
	for _, q := range all {
		if q.PkgPath != p.ForTest && q != p || q.Types == nil || len(q.Errors) != 0 {
			continue
		}
		// qualify returns the name to use for a package, which is empty for p.
		qualify := func(pkg *types.Package) (name string, ok bool) {
			path := pkg.Path()
			if path == p.PkgPath {
				return "", true
			}
			if names[path] == "" {
				names[path] = fmt.Sprintf("vergo_held%d", len(names))
			}
			return names[path], path == p.ForTest || slices.Contains(q.Types.Imports(), pkg)
		}
		add := func(set map[string]bool, t types.Type) {
			t = types.Unalias(t)
			if !nameable(t, p.PkgPath) {
				return
			}
			imports := map[string]string{}
			ok := true
			name := types.TypeString(t, func(pkg *types.Package) string {
				name, can := qualify(pkg)
				ok = ok && can
				if name != "" {
					imports[pkg.Path()] = name
				}
				return name
			})
			if ok {
				set[name] = true
				maps.Copy(held.Imports, imports)
			}
		}
		addError := func(id *ast.Ident) {
			v, ok := q.TypesInfo.ObjectOf(id).(*types.Var)
			if !ok || v.Pkg() == nil || v.Pkg().Scope().Lookup(v.Name()) != v || !types.Identical(v.Type(), types.Universe.Lookup("error").Type()) {
				return
			}
			path, source := v.Pkg().Path(), v.Name()
			if !v.Exported() && path != p.PkgPath {
				return
			}
			name, ok := qualify(v.Pkg())
			if !ok {
				return
			}
			if name != "" {
				held.Imports[path] = name
				source = name + "." + source
			}
			found[source] = HeldError{source, path, v.Pkg().Name(), v.Name()}
		}
		for _, f := range q.Syntax {
			ast.Inspect(f, func(n ast.Node) bool {
				var list []ast.Expr
				switch n := n.(type) {
				case *ast.Ident:
					addError(n)
				case *ast.CallExpr:
					if t := errorTarget(q.TypesInfo, n); t != nil {
						add(looked, t)
					}
				case *ast.TypeAssertExpr:
					list = []ast.Expr{n.Type}
				case *ast.TypeSwitchStmt:
					for _, c := range n.Body.List {
						list = append(list, c.(*ast.CaseClause).List...)
					}
				}
				for _, e := range list {
					if e != nil && q.TypesInfo.Types[e].IsType() {
						add(looked, q.TypesInfo.Types[e].Type)
					}
				}
				return true
			})
		}
		for _, name := range q.Types.Scope().Names() {
			obj, ok := q.Types.Scope().Lookup(name).(*types.TypeName)
			if !ok || obj.IsAlias() || types.IsInterface(obj.Type()) {
				continue
			}
			for _, t := range []types.Type{obj.Type(), types.NewPointer(obj.Type())} {
				if types.NewMethodSet(t).Len() != 0 {
					add(declared, t)
				}
			}
		}
	}
	inputs := ruleInputs(p)
	held.findFakes(p, names, inputs)
	held.findMessages(p, names, inputs)
	held.LookedFor = slices.Sorted(maps.Keys(looked))
	held.Declared = slices.Sorted(maps.Keys(declared))
	for _, source := range slices.Sorted(maps.Keys(found)) {
		held.Errors = append(held.Errors, found[source])
	}
	return held
}

// errorTarget returns T for errors.As(err, &x), where x is a T, and for
// errors.AsType[T](err). It returns nil for other calls.
func errorTarget(info *types.Info, call *ast.CallExpr) types.Type {
	f, ok := typeutil.Callee(info, call).(*types.Func)
	if !ok || f.Pkg() == nil || f.Pkg().Path() != "errors" {
		return nil
	}
	switch f.Name() {
	case "As":
		if len(call.Args) == 2 {
			if p, ok := types.Unalias(info.TypeOf(call.Args[1])).(*types.Pointer); ok {
				return p.Elem()
			}
		}
	case "AsType":
		if results, ok := info.TypeOf(call).(*types.Tuple); ok {
			return results.At(0).Type()
		}
	}
	return nil
}

// nameable reports whether t is a type, other than an interface, that code at
// the top level of package path can write.
func nameable(t types.Type, path string) bool {
	switch t := t.(type) {
	case *types.Basic:
		return t.Kind() != types.UnsafePointer
	case *types.Named:
		obj := t.Obj()
		return !types.IsInterface(t) && t.TypeParams().Len() == 0 && obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope() && (obj.Exported() || obj.Pkg().Path() == path)
	case *types.Pointer:
		return nameable(t.Elem(), path)
	case *types.Slice:
		return nameable(t.Elem(), path)
	case *types.Array:
		return nameable(t.Elem(), path)
	case *types.Map:
		return nameable(t.Key(), path) && nameable(t.Elem(), path)
	}
	return false
}

func (c *Constants) collect(p *packages.Package) {
	set := c.set()
	for e, v := range p.TypesInfo.Types {
		set.add(e, v.Value)
	}
	*c = set.sorted()
}

// constantSet collects constants without repeats.
type constantSet struct {
	ints   map[uint64]bool
	floats map[float64]bool
	texts  map[string]bool
}

func (c *Constants) set() constantSet {
	set := constantSet{map[uint64]bool{}, map[float64]bool{}, map[string]bool{}}
	for _, v := range c.Ints {
		set.ints[v] = true
	}
	for _, v := range c.Floats {
		set.floats[v] = true
	}
	for _, v := range c.Strings {
		set.texts[v] = true
	}
	return set
}

// add records the value of e, which is nil if e is not constant.
func (s constantSet) add(e ast.Expr, value constant.Value) {
	if value == nil {
		return
	}
	switch value.Kind() {
	case constant.Int:
		if x, ok := constant.Uint64Val(value); ok {
			s.ints[x] = true
		} else if x, ok := constant.Int64Val(value); ok {
			s.ints[uint64(x)] = true
		}
		if lit, ok := e.(*ast.BasicLit); ok && lit.Kind == token.CHAR {
			if x, ok := constant.Int64Val(value); ok {
				s.texts[string(rune(x))] = true
			}
		}
	case constant.Float:
		if x, _ := constant.Float64Val(value); !math.IsInf(x, 0) {
			s.floats[x] = true
		}
	case constant.String:
		if x := constant.StringVal(value); len(x) <= 64 {
			s.texts[x] = true
		}
	}
}

// sorted sorts before truncating so that the same source always gives the same
// constants.
func (s constantSet) sorted() Constants {
	c := Constants{slices.Sorted(maps.Keys(s.ints)), slices.Sorted(maps.Keys(s.floats)), slices.Sorted(maps.Keys(s.texts))}
	c.Ints = c.Ints[:min(len(c.Ints), maxConstants)]
	c.Floats = c.Floats[:min(len(c.Floats), maxConstants)]
	c.Strings = c.Strings[:min(len(c.Strings), maxConstants)]
	return c
}

// textsFor holds texts that functions of Go's library accept. A rule that
// reaches such a function gets them like constants of its own code, because
// random texts almost never have the right form.
var textsFor = map[string][]string{
	"time.ParseDuration": {"-1h30m", "1.5s", "1h30m"},
}

// findNear fills Near for the rules in p. It follows the names of functions,
// methods, variables and constants, in p and in the package under test. A call
// through an interface reaches every method with that name.
func findNear(p *packages.Package, all []*packages.Package, rules []Rule) {
	type declaration struct {
		node ast.Node
		info *types.Info
	}
	declared := map[string]declaration{}
	methods := map[string][]string{} // keys of declared by method name
	key := func(obj types.Object) string {
		switch obj := obj.(type) {
		case *types.Func:
			return obj.Origin().FullName()
		case *types.Var, *types.Const:
			if obj.Pkg() != nil && obj.Parent() == obj.Pkg().Scope() {
				return obj.Pkg().Path() + "." + obj.Name()
			}
		}
		return ""
	}
	index := func(q *packages.Package) {
		add := func(name *ast.Ident, node ast.Node) {
			k := key(q.TypesInfo.Defs[name])
			if _, ok := declared[k]; ok || k == "" {
				return
			}
			declared[k] = declaration{node, q.TypesInfo}
			if f, ok := node.(*ast.FuncDecl); ok && f.Recv != nil {
				methods[name.Name] = append(methods[name.Name], k)
			}
		}
		for _, file := range q.Syntax {
			for _, d := range file.Decls {
				switch d := d.(type) {
				case *ast.FuncDecl:
					add(d.Name, d)
				case *ast.GenDecl:
					for _, spec := range d.Specs {
						if v, ok := spec.(*ast.ValueSpec); ok {
							for _, name := range v.Names {
								add(name, v)
							}
						}
					}
				}
			}
		}
	}
	index(p)
	for _, q := range all {
		if q != p && q.PkgPath == p.ForTest && len(q.Errors) == 0 {
			index(q)
		}
	}
	for i := range rules {
		set := (&Constants{}).set()
		start := p.PkgPath + "." + rules[i].Name
		seen := map[string]bool{start: true}
		var visit func(k string)
		visit = func(k string) {
			d := declared[k]
			if d.node == nil {
				return
			}
			ast.Inspect(d.node, func(n ast.Node) bool {
				if e, ok := n.(ast.Expr); ok {
					set.add(e, d.info.Types[e].Value)
				}
				id, ok := n.(*ast.Ident)
				if !ok {
					return true
				}
				next := []string{key(d.info.Uses[id])}
				if f, ok := d.info.Uses[id].(*types.Func); ok && f.Signature().Recv() != nil && types.IsInterface(f.Signature().Recv().Type()) {
					next = methods[id.Name]
				}
				for _, k := range next {
					if !seen[k] {
						seen[k] = true
						for _, text := range textsFor[k] {
							set.texts[text] = true
						}
						visit(k)
					}
				}
				return true
			})
		}
		visit(start)
		rules[i].Near = set.sorted()
	}
}

// addErrors skips issues already reported by another variant of the package.
func (r *RuleReport) addErrors(issues []DiscoveryIssue) {
	for _, issue := range issues {
		// go list does not compile tests, so its advice would not show the error.
		issue.NextAction = strings.Replace(issue.NextAction, "`go list -deps ", "`go vet ", 1)
		if !slices.ContainsFunc(r.Errors, func(e DiscoveryIssue) bool {
			return e.Message == issue.Message && (e.Location == nil) == (issue.Location == nil) &&
				(e.Location == nil || *e.Location == *issue.Location)
		}) {
			r.Errors = append(r.Errors, issue)
		}
	}
}

func packageRules(dir string, p *packages.Package, run *regexp.Regexp) []Rule {
	var rules []Rule
	for _, file := range p.Syntax {
		if !strings.HasSuffix(p.Fset.PositionFor(file.Package, false).Filename, "_test.go") {
			continue
		}
		for _, node := range file.Decls {
			decl, ok := node.(*ast.FuncDecl)
			if !ok || decl.Recv != nil || !rulename.Match(decl.Name.Name) || run != nil && !run.MatchString(decl.Name.Name) {
				continue
			}
			obj, ok := p.TypesInfo.Defs[decl.Name].(*types.Func)
			if !ok {
				continue
			}
			sig := obj.Signature()
			rule := Rule{
				Package: p.PkgPath, Name: obj.Name(),
				Signature: strings.TrimPrefix(types.TypeString(sig, types.RelativeTo(p.Types)), "func"),
				Location:  *discoveryLocation(dir, p.Fset.PositionFor(decl.Name.Pos(), false), "declaration"),
				Tested:    p.ForTest, PackageName: p.Name,
			}
			for v := range sig.Params().Variables() {
				rule.Inputs = append(rule.Inputs, cmp.Or(v.Name(), "_"))
			}
			rule.inspect(dir, p, decl.Body)
			rule.findEarlyReturns(dir, p, decl.Body)
			if problem := ruleProblem(sig); problem != "" {
				rule.Status = RuleInvalid
				rule.Issue = &DiscoveryIssue{
					Code: "invalid_rule", Message: problem, Location: &rule.Location,
					NextAction: fmt.Sprintf("Write it as func %s(inputs...) bool, or rename it if it is not a rule.", rule.Name),
				}
			}
			rules = append(rules, rule)
		}
	}
	return rules
}

// inspect records what the body of a rule does, for warnings about its meaning.
func (r *Rule) inspect(dir string, p *packages.Package, body ast.Node) {
	wrap := func(pos token.Pos, op token.Token, x ast.Expr) {
		switch op {
		case token.ADD, token.MUL, token.SHL, token.ADD_ASSIGN, token.MUL_ASSIGN, token.SHL_ASSIGN, token.INC:
		default:
			return
		}
		v := p.TypesInfo.Types[x]
		if v.Type == nil || r.Wraps != nil {
			return
		}
		if b, ok := v.Type.Underlying().(*types.Basic); ok && b.Info()&types.IsInteger != 0 {
			r.Wraps = discoveryLocation(dir, p.Fset.PositionFor(pos, false), "expression")
		}
	}
	ast.Inspect(body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.Ident:
			if _, ok := p.TypesInfo.Uses[n].(*types.Func); ok {
				r.CallsCode = true
			}
		case *ast.BinaryExpr:
			if p.TypesInfo.Types[n].Value == nil {
				wrap(n.OpPos, n.Op, n)
			}
		case *ast.AssignStmt:
			wrap(n.TokPos, n.Tok, n.Lhs[0])
		case *ast.IncDecStmt:
			wrap(n.TokPos, n.Tok, n.X)
		}
		return true
	})
}

// findEarlyReturns looks only at the branches before the last statement. A
// return inside a loop often means that the rule found what it wanted, and so
// does any return true in a rule that otherwise ends in return false. A branch
// that could return something else before its return true has checked something.
func (r *Rule) findEarlyReturns(dir string, p *packages.Package, body *ast.BlockStmt) {
	returns := func(s ast.Stmt, value string) *ast.Ident {
		if ret, ok := s.(*ast.ReturnStmt); ok && len(ret.Results) == 1 {
			if id, ok := ret.Results[0].(*ast.Ident); ok && p.TypesInfo.Uses[id] == types.Universe.Lookup(value) {
				return id
			}
		}
		return nil
	}
	if len(body.List) == 0 || returns(body.List[len(body.List)-1], "false") != nil {
		return
	}
	for _, s := range body.List[:len(body.List)-1] {
		checked := map[ast.Stmt]bool{}
		check := func(list []ast.Stmt) {
			if len(list) == 0 {
				return
			}
			last := list[len(list)-1]
			if returns(last, "true") == nil {
				return
			}
			for _, before := range list[:len(list)-1] {
				ast.Inspect(before, func(n ast.Node) bool {
					if ret, ok := n.(*ast.ReturnStmt); ok && returns(ret, "true") == nil {
						checked[last] = true
					}
					_, inner := n.(*ast.FuncLit)
					return !inner
				})
			}
		}
		ast.Inspect(s, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.ForStmt, *ast.RangeStmt, *ast.FuncLit:
				return false
			case *ast.BlockStmt:
				check(n.List)
			case *ast.CaseClause:
				check(n.Body)
			case *ast.ReturnStmt:
				if checked[n] {
					return true
				}
				if id := returns(n, "true"); id != nil {
					at := p.Fset.PositionFor(id.Pos(), false)
					r.EarlyReturns = append(r.EarlyReturns, EarlyReturn{*discoveryLocation(dir, at, "statement"), at.Offset})
				}
			}
			return true
		})
	}
}

func ruleProblem(sig *types.Signature) string {
	switch {
	case sig.TypeParams().Len() != 0:
		return "a rule cannot have type parameters"
	case sig.Params().Len() == 0:
		return "a rule needs at least one input"
	case sig.Variadic():
		return "a rule cannot be variadic"
	case sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Bool]):
		return "a rule must return a single bool"
	}
	return ""
}

// probe lowers and renders the undecided rules of the packages under test.
func (r *RuleReport) probe(cfg packages.Config, patterns []string, all bool) error {
	cfg.Mode = packages.LoadAllSyntax | packages.NeedForTest
	ps, err := loadPackages(&cfg, patterns...)
	if err != nil {
		return fmt.Errorf("load Go packages: %w", err)
	}
	_, src := allPackages(ps)
	known := sourcesOf(ps, cfg)
	for i, p := range ps {
		// The external test package has its own path, so ForTest and the path
		// together identify a variant.
		if p.ForTest == "" || !slices.ContainsFunc(r.Rules, func(rule Rule) bool { return rule.Status == "" && rule.Package == p.PkgPath }) {
			continue
		}
		if src[i] == nil {
			return fmt.Errorf("%s: missing SSA package", p.PkgPath)
		}
		src[i].Build()
		for j := range r.Rules {
			rule := &r.Rules[j]
			if rule.Status != "" || rule.Package != p.PkgPath {
				continue
			}
			f := src[i].Func(rule.Name)
			if f == nil {
				return fmt.Errorf("%s: no SSA function for %s", p.PkgPath, rule.Name)
			}
			prog, err := modelRule(known, f, p.TypesSizes)
			if err != nil {
				rule.Status, rule.Issue = RuleBlocked, ruleBlocker(cfg.Dir, f.String(), err, &rule.Location)
				continue
			}
			rule.Status, rule.Program = RuleReady, prog
		}
	}
	if all {
		r.listBlockers(cfg, ps)
	}
	for _, rule := range r.Rules {
		if rule.Status == "" {
			return fmt.Errorf("%s.%s disappeared between package loads", rule.Package, rule.Name)
		}
	}
	return nil
}

// listBlockers looks for everything that blocks each blocked rule. It comes after
// the models of all rules, because it changes the syntax while it works.
func (r *RuleReport) listBlockers(cfg packages.Config, ps []*packages.Package) {
	b := newBlockerSearch(cfg)
	for i := range r.Rules {
		rule := &r.Rules[i]
		if rule.Status != RuleBlocked {
			continue
		}
		for _, p := range ps {
			if p.ForTest == "" || p.PkgPath != rule.Package {
				continue
			}
			if decl := functionDeclaration(p, rule.Name); decl != nil {
				rule.Blockers, rule.Complete = b.list(p, decl, true)
				break
			}
		}
	}
}

func functionDeclaration(p *packages.Package, selector string) *ast.FuncDecl {
	for _, file := range p.Syntax {
		for _, d := range file.Decls {
			if decl, ok := d.(*ast.FuncDecl); ok && declaredSelector(p, decl) == selector {
				return decl
			}
		}
	}
	return nil
}

// declaredSelector names decl the way scan does: Func, or Type.Method.
func declaredSelector(p *packages.Package, decl *ast.FuncDecl) string {
	f, ok := p.TypesInfo.Defs[decl.Name].(*types.Func)
	if !ok {
		return ""
	}
	if recv := f.Signature().Recv(); recv != nil {
		if named, ok := types.Unalias(derefType(recv.Type())).(*types.Named); ok {
			return named.Obj().Name() + "." + f.Name()
		}
	}
	return f.Name()
}

// modelRule decides whether a rule is ready.
func modelRule(known *errorSources, f *ssa.Function, sizes types.Sizes) (prog *Program, err error) {
	defer blockCrash(&prog, &err)
	g := newGraph(f.Prog, sizes)
	g.errors = known.next()
	g.rule, g.zones = true, g.bits == 64
	if prog, err = g.root(f); err != nil {
		prog, err = g.withNils(f, err)
	}
	if err == nil {
		prog.shortenTimes()
		_, err = Render(prog, "auto")
	}
	return prog, err
}

func ruleBlocker(dir, name string, err error, declaration *Location) *DiscoveryIssue {
	issue := explainBlocker(dir, name, err, "unsupported_rule", declaration)
	issue.NextAction = "Vergo cannot model this rule or the code it calls yet. vergo try can still test it."
	return &issue
}
