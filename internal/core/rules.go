package core

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/types"
	"regexp"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa/ssautil"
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
	report := RuleReport{Rules: []Rule{}}
	fail := func(err error) (RuleReport, error) {
		report.Errors = append(report.Errors, loadIssue(dir, "", "", err.Error()))
		return report, err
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
	cfg.Tests = true
	cfg.Mode = packages.LoadSyntax | packages.NeedForTest
	ps, err := packages.Load(&cfg, patterns...)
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
		for _, rule := range packageRules(dir, p, run) {
			report.Rules = append(report.Rules, rule)
			if rule.Status == "" && !slices.Contains(probe, p.ForTest) {
				probe = append(probe, p.ForTest)
			}
		}
	}
	if len(probe) != 0 {
		if err := report.probe(cfg, probe); err != nil {
			return fail(err)
		}
	}
	slices.SortFunc(report.Rules, func(a, b Rule) int {
		return cmp.Or(cmp.Compare(a.Package, b.Package), compareLocations(a.Location, b.Location))
	})
	if len(report.Errors) != 0 {
		return report, errors.New("failed to load Go packages")
	}
	return report, nil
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

// isRuleName follows go test: Rule must be followed by a name that does not
// start with a lowercase letter.
func isRuleName(name string) bool {
	rest, ok := strings.CutPrefix(name, "Rule")
	first, _ := utf8.DecodeRuneInString(rest)
	return ok && rest != "" && !unicode.IsLower(first)
}

func packageRules(dir string, p *packages.Package, run *regexp.Regexp) []Rule {
	var rules []Rule
	for _, file := range p.Syntax {
		if !strings.HasSuffix(p.Fset.PositionFor(file.Package, false).Filename, "_test.go") {
			continue
		}
		for _, node := range file.Decls {
			decl, ok := node.(*ast.FuncDecl)
			if !ok || decl.Recv != nil || !isRuleName(decl.Name.Name) || run != nil && !run.MatchString(decl.Name.Name) {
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
			}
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
func (r *RuleReport) probe(cfg packages.Config, patterns []string) error {
	cfg.Mode = packages.LoadAllSyntax | packages.NeedForTest
	ps, err := packages.Load(&cfg, patterns...)
	if err != nil {
		return fmt.Errorf("load Go packages: %w", err)
	}
	_, src := ssautil.AllPackages(ps, 0)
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
			prog, err := lowerRoot(f, p.TypesSizes)
			if err == nil {
				_, err = Render(prog, "auto")
			}
			if err != nil {
				rule.Status, rule.Issue = RuleBlocked, ruleBlocker(cfg.Dir, err, &rule.Location)
				continue
			}
			rule.Status = RuleReady
		}
	}
	for _, rule := range r.Rules {
		if rule.Status == "" {
			return fmt.Errorf("%s.%s disappeared between package loads", rule.Package, rule.Name)
		}
	}
	return nil
}

func ruleBlocker(dir string, err error, declaration *Location) *DiscoveryIssue {
	issue := &DiscoveryIssue{
		Code: "unsupported_rule", Message: err.Error(), Location: declaration, Feature: messageFeature(err.Error()),
		NextAction: "Vergo cannot model this rule or the code it calls yet.",
	}
	var op *instructionError
	if errors.As(err, &op) {
		issue.Code, issue.Message = op.code, op.message
		issue.Feature = cmp.Or(op.feature, messageFeature(op.message))
		if at := discoveryLocation(dir, op.position, "instruction"); at != nil {
			issue.Location = at
		}
	}
	return issue
}
