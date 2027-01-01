package core

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/selector"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type DiscoveryReport struct {
	Patterns []string            `json:"patterns"`
	Packages []DiscoveredPackage `json:"packages"`
	Errors   []DiscoveryIssue    `json:"errors,omitempty"`
	Stats    DiscoveryStats      `json:"stats"`
}

type DiscoveryStats struct {
	Packages   int `json:"packages"`
	LoadErrors int `json:"load_errors"`
	Candidates int `json:"candidates"`
	Blocked    int `json:"blocked"`
	// Functions in generated files are counted only here. A scan of packages
	// checks them only when it is asked to.
	GeneratedSkipped    int            `json:"generated_skipped"`
	GeneratedCandidates int            `json:"generated_candidates"`
	GeneratedBlocked    int            `json:"generated_blocked"`
	BlockerCounts       map[string]int `json:"blocker_counts"`
	// FeatureCounts counts blocked symbols by blocker feature. Blockers
	// without a feature are counted under "untagged".
	FeatureCounts  map[string]int `json:"feature_counts"`
	Probes         int            `json:"probes"`
	SSAPackages    int            `json:"ssa_packages"`
	DiscoveryMS    float64        `json:"discovery_ms"`
	ProbeMS        float64        `json:"probe_ms"`
	ElapsedMS      float64        `json:"elapsed_ms"`
	AllocatedBytes uint64         `json:"allocated_bytes"`
	HeapAllocBytes uint64         `json:"heap_alloc_bytes"`
}

type DiscoveredPackage struct {
	FailedStage string             `json:"failed_stage,omitempty"`
	Package     string             `json:"package"`
	Status      string             `json:"status"`
	IntBits     int                `json:"int_bits,omitempty"`
	Errors      []DiscoveryIssue   `json:"errors,omitempty"`
	Symbols     []DiscoveredSymbol `json:"symbols,omitempty"`
}

type DiscoveredSymbol struct {
	Selection
	FailedStage string `json:"failed_stage,omitempty"`
	BoundaryDomain
	Selector           string          `json:"selector"`
	QualifiedName      string          `json:"qualified_name"`
	Kind               string          `json:"kind"`
	Signature          string          `json:"signature"`
	SignatureSupported bool            `json:"signature_supported"`
	Status             string          `json:"status"`
	Location           Location        `json:"location"`
	Blocker            *DiscoveryIssue `json:"blocker,omitempty"`
	// Blockers lists every known blocker of a blocked symbol. Only
	// DiscoverBlockers fills it.
	Blockers []Blocker `json:"blockers,omitempty"`
	// Complete says that the compiler accepts the symbol without the code that
	// Blockers lists.
	Complete bool `json:"blockers_complete,omitempty"`
	// SkippedFields states, for each struct of a candidate method, which Go
	// fields have no model and what that means for a proof.
	SkippedFields []string `json:"skipped_fields,omitempty"`
	// UnknownCalls states what the model of a candidate says about calls to code
	// that Vergo does not know.
	UnknownCalls string `json:"unknown_calls,omitempty"`

	refused *DiscoveryIssue // the signature needs the model of calls to unknown code
	// Generated marks a function in a file with a "Code generated" comment.
	Generated bool `json:"generated,omitempty"`
	// RuleLimit says which rules cannot call a candidate yet, if any.
	RuleLimit  string `json:"rule_limit,omitempty"`
	NextAction string `json:"next_action"`
}

type DiscoveryIssue struct {
	Code string `json:"code"`
	// Feature is the Go language feature behind a symbol blocker, from
	// internal/core/features.go. It is empty when no feature fits.
	Feature    Feature   `json:"feature,omitempty"`
	Message    string    `json:"message"`
	Location   *Location `json:"location,omitempty"`
	NextAction string    `json:"next_action"`
}

const (
	discoveryLoaded    = "loaded"
	discoveryLoadError = "load_error"
	discoveryCandidate = "candidate"
	discoveryBlocked   = "blocked"
	discoverySkipped   = "skipped" // in a generated file, so nothing was checked
)

// DiscoverOptions says what a look at whole packages includes.
type DiscoverOptions struct {
	// Blockers estimates everything that blocks each blocked symbol. It looks at
	// each part of a function on its own, so it names things that do not matter
	// and misses others. DiscoverBlockers is slower and asks the compiler.
	Blockers bool
	// Generated checks the functions in generated files too.
	Generated bool
}

// Discover inventories Go declarations and checks extraction and auto rendering
// in the active Go build context. It neither runs Lean nor verifies a property.
// It lists functions in generated files without checking them.
func Discover(dir string, patterns ...string) (DiscoveryReport, error) {
	return DiscoverWith(dir, DiscoverOptions{}, patterns...)
}

// DiscoverWith is Discover with options.
func DiscoverWith(dir string, options DiscoverOptions, patterns ...string) (DiscoveryReport, error) {
	detail := firstBlocker
	if options.Blockers {
		detail = estimatedBlockers
	}
	return discover(dir, "", detail, options.Generated, patterns...)
}

// DiscoverBlockers is DiscoverSelector with everything that blocks each blocked
// symbol. An empty selected stands for all symbols. It asks the compiler again
// without each blocker, which takes seconds for one symbol.
func DiscoverBlockers(dir, selected string, patterns ...string) (DiscoveryReport, error) {
	return discover(dir, selected, everyBlocker, true, patterns...)
}

// blockerDetail is what discover finds out about a blocked symbol.
type blockerDetail int

const (
	firstBlocker blockerDetail = iota
	everyBlocker
	estimatedBlockers
)

// probes reports whether s needs the SSA form of its package.
func (d blockerDetail) probes(s DiscoveredSymbol) bool {
	return s.Status == "" || d != firstBlocker && s.Status == discoveryBlocked
}

// DiscoverSelector probes one requested instantiation.
func DiscoverSelector(dir, pkg, selected string) (DiscoveryReport, error) {
	return discover(dir, selected, firstBlocker, true, pkg)
}

// generatedOnly is a loading hint. Inspect just the headers of files selected
// by Go, stopping at the first ordinary file. The typed load still decides
// which declarations to report and which to probe.
func generatedOnly(cfg packages.Config, patterns []string) bool {
	cfg.Mode = packages.NeedName | packages.NeedFiles
	ps, err := packages.Load(&cfg, patterns...)
	if err != nil {
		return false
	}
	found := false
	for _, p := range ps {
		for _, name := range p.GoFiles {
			f, err := parser.ParseFile(token.NewFileSet(), name, nil, parser.PackageClauseOnly|parser.ParseComments)
			if err != nil || !ast.IsGenerated(f) {
				return false
			}
			found = true
		}
	}
	return found
}

func discover(dir, selected string, detail blockerDetail, generated bool, patterns ...string) (report DiscoveryReport, err error) {
	if len(patterns) == 0 {
		patterns = []string{"./..."}
	}
	report = DiscoveryReport{
		Patterns: slices.Clone(patterns),
		Packages: []DiscoveredPackage{},
		Stats:    DiscoveryStats{BlockerCounts: map[string]int{}, FeatureCounts: map[string]int{}},
	}
	start := time.Now()
	var before runtime.MemStats
	runtime.ReadMemStats(&before)
	defer func() {
		report.Stats.LoadErrors += len(report.Errors)
		report.Stats.ElapsedMS = milliseconds(time.Since(start))
		var after runtime.MemStats
		runtime.ReadMemStats(&after)
		report.Stats.AllocatedBytes = after.TotalAlloc - before.TotalAlloc
		report.Stats.HeapAllocBytes = after.HeapAlloc
	}()
	cfg := packageConfig(dir)
	cleanup, err := protectModuleMetadata(&cfg)
	if err != nil {
		report.Stats.DiscoveryMS = milliseconds(time.Since(start))
		report.Errors = append(report.Errors, loadIssue(dir, "", "", err.Error()))
		return report, err
	}
	defer cleanup()
	patterns = workspacePatterns(cfg, patterns)
	// LoadSyntax asks go list to compile dependency exports. Ordinary scans
	// need the dependency source for SSA anyway. Load it once and reuse the
	// same types for signature checks and probing.
	cfg.Mode = packages.LoadAllSyntax
	if !generated && generatedOnly(cfg, patterns) {
		cfg.Mode = packages.LoadSyntax
	}
	if detail != firstBlocker {
		cfg.Mode |= packages.NeedModule
	}
	ps, err := loadPackages(&cfg, patterns...)
	if err != nil {
		report.Stats.DiscoveryMS = milliseconds(time.Since(start))
		report.Errors = append(report.Errors, loadIssue(dir, "", "", err.Error()))
		return report, fmt.Errorf("discover Go packages: %w", err)
	}
	if len(ps) == 0 {
		err := emptyDiscoveryError(cfg, patterns)
		report.Stats.DiscoveryMS = milliseconds(time.Since(start))
		report.Errors = append(report.Errors, loadIssue(dir, "", "", err.Error()))
		return report, err
	}
	// Only a full scan from the module root answers the same question
	// as sourceTable.loadModule. Include packages with no probes too:
	// their declarations can rule out an error comparison or a sealed call.
	var module []*packages.Package
	if cfg.Mode&packages.NeedDeps != 0 && len(patterns) == 1 && patterns[0] == "./..." {
		if root, err := filepath.Abs(dir); err == nil && root == moduleRoot(dir) {
			module = slices.Clone(ps)
		}
	}
	slices.SortFunc(ps, func(a, b *packages.Package) int { return cmp.Compare(a.PkgPath, b.PkgPath) })
	var probes []*packages.Package
	for _, p := range ps {
		pkg := DiscoveredPackage{Package: relativePath(dir, p.PkgPath), Status: discoveryLoaded}
		if issues := packageIssues(dir, p); len(issues) != 0 {
			pkg.Status, pkg.Errors, pkg.FailedStage = discoveryLoadError, issues, "load"
		} else {
			pkg.IntBits = int(8 * p.TypesSizes.Sizeof(types.Typ[types.Int]))
			pkg.Symbols = packageSymbols(dir, p, selected, generated)
			if selected != "" && len(pkg.Symbols) == 0 {
				pkg.Status, pkg.FailedStage = discoveryLoadError, "declaration"
				pkg.Errors = []DiscoveryIssue{{Code: "symbol_not_found", Message: fmt.Sprintf("missing declaration %q", selected), NextAction: "Scan the package without a selector."}}
			}
			if slices.ContainsFunc(pkg.Symbols, detail.probes) {
				probes = append(probes, p)
			}
		}
		report.Packages = append(report.Packages, pkg)
	}
	report.Stats.DiscoveryMS = milliseconds(time.Since(start))
	if len(probes) != 0 {
		probeStart := time.Now()
		report.probe(cfg, probes, module, detail)
		report.Stats.ProbeMS = milliseconds(time.Since(probeStart))
	}
	report.Stats.Packages = len(report.Packages)
	for _, p := range report.Packages {
		if p.Status == discoveryLoadError {
			report.Stats.LoadErrors++
		}
		for _, s := range p.Symbols {
			switch {
			case s.Status == discoverySkipped:
				report.Stats.GeneratedSkipped++
			case s.Generated && s.Status == discoveryCandidate:
				report.Stats.GeneratedCandidates++
			case s.Generated && s.Status == discoveryBlocked:
				report.Stats.GeneratedBlocked++
			case s.Status == discoveryCandidate:
				report.Stats.Candidates++
			case s.Status == discoveryBlocked:
				report.Stats.Blocked++
				report.Stats.BlockerCounts[s.Blocker.Code]++
				report.Stats.FeatureCounts[cmp.Or(string(s.Blocker.Feature), "untagged")]++
			}
		}
	}
	if report.Stats.LoadErrors != 0 {
		return report, fmt.Errorf("failed to load %d Go package(s)", report.Stats.LoadErrors)
	}
	return report, nil
}

func milliseconds(duration time.Duration) float64 {
	return float64(duration) / float64(time.Millisecond)
}

func packageIssues(dir string, p *packages.Package) []DiscoveryIssue {
	var issues []DiscoveryIssue
	for _, e := range p.Errors {
		issues = append(issues, loadIssue(dir, p.PkgPath, e.Pos, e.Msg))
	}
	if len(issues) == 0 && p.IllTyped {
		packages.Visit([]*packages.Package{p}, func(dep *packages.Package) bool {
			for _, e := range dep.Errors {
				issues = append(issues, loadIssue(dir, p.PkgPath, e.Pos, e.Msg))
			}
			return true
		}, nil)
	}
	if len(issues) == 0 && (p.IllTyped || p.Types == nil || p.TypesSizes == nil) {
		issues = append(issues, loadIssue(dir, p.PkgPath, "", "missing or invalid package types"))
	}
	slices.SortFunc(issues, func(a, b DiscoveryIssue) int {
		if a.Location != nil && b.Location != nil {
			if order := compareLocations(*a.Location, *b.Location); order != 0 {
				return order
			}
		}
		if a.Location == nil && b.Location != nil {
			return 1
		}
		if a.Location != nil && b.Location == nil {
			return -1
		}
		return cmp.Compare(a.Message, b.Message)
	})
	return issues
}

func loadIssue(dir, pkg, pos, msg string) DiscoveryIssue {
	target := relativePath(dir, pkg)
	if target == "" {
		target = "./..."
	} else if strings.HasPrefix(target, "-") {
		target = "./" + target
	}
	return DiscoveryIssue{
		Code:       "package_load_error",
		Message:    strings.ReplaceAll(msg, filepath.Clean(dir)+string(filepath.Separator), ""),
		Location:   discoveryLocation(dir, parsePackagePosition(pos), "go_loader"),
		NextAction: fmt.Sprintf("Check the Go build with `go list -deps %s`.", shellWord(target)),
	}
}

func parsePackagePosition(s string) token.Position {
	// Work from the end so Windows paths and filenames containing colons work.
	last := strings.LastIndexByte(s, ':')
	if last < 0 {
		return token.Position{}
	}
	n, err := strconv.Atoi(s[last+1:])
	if err != nil {
		return token.Position{}
	}
	file := s[:last]
	if colon := strings.LastIndexByte(file, ':'); colon >= 0 {
		if line, err := strconv.Atoi(file[colon+1:]); err == nil {
			return token.Position{Filename: file[:colon], Line: line, Column: n}
		}
	}
	return token.Position{Filename: file, Line: n}
}

func packageSymbols(dir string, p *packages.Package, selected string, all bool) []DiscoveredSymbol {
	base := selector.Base(selected)
	var symbols []DiscoveredSymbol
	qualify := (*types.Package).Path
	for _, file := range p.Syntax {
		generated := ast.IsGenerated(file)
		for _, node := range file.Decls {
			decl, ok := node.(*ast.FuncDecl)
			if !ok {
				continue
			}
			obj, ok := p.TypesInfo.Defs[decl.Name].(*types.Func)
			if !ok {
				continue
			}
			sig := obj.Signature()
			position := p.Fset.PositionFor(decl.Name.Pos(), false)
			symbol := DiscoveredSymbol{
				Selector: obj.Name(), QualifiedName: p.PkgPath + "." + obj.Name(), Kind: "function",
				Signature: types.TypeString(sig, qualify), Location: *discoveryLocation(dir, position, "declaration"),
				Generated: generated,
			}
			if recv := sig.Recv(); recv != nil {
				typ := types.Unalias(recv.Type())
				qualifiedReceiver := typ
				if ptr, ok := typ.(*types.Pointer); ok {
					typ = types.Unalias(ptr.Elem())
					qualifiedReceiver = types.NewPointer(typ)
				}
				if named, ok := typ.(*types.Named); ok {
					symbol.Selector = named.Obj().Name() + "." + obj.Name()
				}
				symbol.QualifiedName = "(" + types.TypeString(qualifiedReceiver, qualify) + ")." + obj.Name()
				symbol.Kind = "method"
			}
			if selected != "" && symbol.Selector != base {
				continue
			}
			if generated && !all {
				target := cmp.Or(relativePath(dir, p.PkgPath), p.PkgPath) + ":" + symbol.Selector
				symbol.Status = discoverySkipped
				symbol.NextAction = fmt.Sprintf("Check it with `vergo scan %s`, or all generated code with `--generated`.", shellWord(target))
				symbols = append(symbols, symbol)
				continue
			}
			requested := symbol.Selector
			if selected != "" {
				requested = selected
			}
			symbol.Selection = describeDeclaration(requested, sig)
			_, args, err := resolveSelector(p.Types, requested)
			if err != nil {
				symbol.block("unsupported_type_parameters", err.Error(), &symbol.Location)
			} else {
				checkDiscoverySignature(p.Fset, dir, sig, decl, &symbol, args)
			}
			if symbol.Blocker != nil {
				symbol.FailedStage = "signature"
			}
			symbols = append(symbols, symbol)
		}
	}
	slices.SortFunc(symbols, func(a, b DiscoveredSymbol) int {
		return cmp.Or(cmp.Compare(a.QualifiedName, b.QualifiedName), compareLocations(a.Location, b.Location))
	})
	return symbols
}

func checkDiscoverySignature(fset *token.FileSet, dir string, sig *types.Signature, decl *ast.FuncDecl, symbol *DiscoveredSymbol, args []types.Type) {
	first := *symbol
	other := first
	if concrete := instantiated(sig, args); concrete != nil {
		last := *symbol
		if checkDiscoverySignature(fset, dir, concrete, decl, &last, nil); last.Blocker == nil {
			*symbol = last
			return
		}
	}
	checkSignature(fset, dir, sig, decl, symbol, args, signatureRules{})
	if symbol.Blocker == nil {
		return
	}
	// Only SSA can tell whether pointers can be values.
	if checkSignature(fset, dir, sig, decl, &other, args, signatureRules{pointers: true}); other.Blocker == nil || symbol.Blocker.Feature == FeaturePointer {
		*symbol = other
	}
	if symbol.Blocker == nil {
		return
	}
	// A map in a struct can have a model and yet lead to a type that has none. The
	// function may never read that map.
	next := first
	if checkSignature(fset, dir, sig, decl, &next, args, signatureRules{pointers: true, skipMaps: true}); next.Blocker == nil {
		next.refused = symbol.Blocker
		*symbol = next
		return
	}
	if slices.ContainsFunc(slices.Collect(sig.Params().Variables()), func(v *types.Var) bool { return opaqueMap(v.Type()) != nil }) {
		next := first
		if checkSignature(fset, dir, sig, decl, &next, args, signatureRules{pointers: true, opaque: true}); next.Blocker == nil {
			next.refused = symbol.Blocker
			*symbol = next
			return
		}
	}
	if !callsParameter(decl) {
		return
	}
	for _, pointers := range []bool{false, true} {
		next := first
		if checkSignature(fset, dir, sig, decl, &next, args, signatureRules{pointers: pointers, unknown: true}); next.Blocker == nil {
			next.refused = symbol.Blocker
			*symbol = next
			return
		}
	}
}

// callsParameter reports whether the function calls a function that it gets.
func callsParameter(decl *ast.FuncDecl) bool {
	names := map[string]bool{}
	for _, field := range decl.Type.Params.List {
		for _, name := range field.Names {
			names[name.Name] = true
		}
	}
	found := false
	if decl.Body != nil {
		ast.Inspect(decl.Body, func(n ast.Node) bool {
			if call, ok := n.(*ast.CallExpr); ok {
				id, ok := ast.Unparen(call.Fun).(*ast.Ident)
				found = found || ok && names[id.Name]
			}
			return !found
		})
	}
	return found
}

// signatureRules say which types have a model in a signature.
type signatureRules struct {
	pointers bool // pointers as values
	unknown  bool // calls of unknown code
	opaque   bool // maps whose elements have no model
	skipMaps bool // no maps in structs
}

func checkSignature(fset *token.FileSet, dir string, sig *types.Signature, decl *ast.FuncDecl, symbol *DiscoveredSymbol, args []types.Type, rules signatureRules) {
	switch {
	case sig.Recv() == nil && (decl.Name.Name == "init" || decl.Name.Name == "_"):
		symbol.block("unselectable_declaration", "this declaration cannot be called as an entry point", &symbol.Location)
		return
	}
	l := lowering{p: &Program{}}
	if err := l.specialize(sig, args...); err != nil {
		symbol.block("unsupported_type_parameters", err.Error(), &symbol.Location)
		symbol.Blocker.Feature = FeatureGeneric
		return
	}
	root := l.entryBoundary(sig)
	if v := root.mapResult; v != nil {
		symbol.block("unsupported_result", fmt.Sprintf("unsupported map result %s", v.Type()), discoveryLocation(dir, fset.PositionFor(v.Pos(), false), "result"))
		symbol.Blocker.Feature = FeatureMap
		return
	}
	if root == (entryBoundary{}) {
		l.graph = &graph{fieldMaps: true, skips: signatureSkips(sig, fieldRules{maps: true}, resultStructs(sig)...)}
		if rules.pointers {
			l.graph = &graph{fieldMaps: !rules.skipMaps, opaqueMaps: rules.opaque, skips: pointerSkips(fieldRules{maps: !rules.skipMaps, bareMaps: rules.opaque}), pointers: true, variants: &variantSet{open: true, errors: &errorQuestions{}}}
			l.graph.skips.variants = l.graph.variants
		}
		if rules.unknown {
			l.graph.unknown = &ssa.Function{} // Only SSA can tell which calls it has.
		}
		if recv := sig.Recv(); recv != nil {
			location := discoveryLocation(dir, fset.PositionFor(decl.Recv.Pos(), false), "receiver")
			receiverType, err := valueReceiver(recv.Type())
			if _, pointer := types.Unalias(recv.Type()).(*types.Pointer); pointer {
				// Only SSA can distinguish a getter from a writer returning a value.
				receiverType, err = methodReceiver(sig)
			}
			if err != nil {
				symbol.block("unsupported_receiver", fmt.Sprintf("receiver %s: %s", recv.Type(), err), location)
				symbol.Blocker.Feature = FeatureMethod
				return
			}
			typ := l.argument(receiverType)
			if typ == "" {
				symbol.block("unsupported_receiver", fmt.Sprintf("unsupported receiver type %s", recv.Type()), location)
				symbol.Blocker.Feature = cmp.Or(typeFeature(types.Unalias(recv.Type())), FeatureMethod)
				return
			}
		}
		for v := range sig.Params().Variables() {
			typ := l.argument(v.Type())
			if typ == "" {
				symbol.block("unsupported_argument", fmt.Sprintf("unsupported argument %s", v.Type()), discoveryLocation(dir, fset.PositionFor(v.Pos(), false), "parameter"))
				symbol.Blocker.Feature = typeFeature(v.Type())
				if last := sig.Params().Len() - 1; sig.Variadic() && v == sig.Params().At(last) {
					symbol.Blocker.Feature = FeatureVariadic
				}
				return
			}
		}
		for v := range sig.Results().Variables() {
			t := v.Type()
			if returnsReceiverType(sig) {
				break // Only SSA can tell whether it returns the receiver.
			}
			if named := structPointer(t); named != nil && !hasPointerReceiver(sig) && !rules.pointers {
				t = named // Only SSA can tell whether the struct is always new.
			}
			if l.argument(t) == "" {
				symbol.block("unsupported_result", fmt.Sprintf("unsupported result %s", v.Type()), discoveryLocation(dir, fset.PositionFor(v.Pos(), false), "result"))
				symbol.Blocker.Feature = typeFeature(v.Type())
				return
			}
		}
	}
	symbol.SignatureSupported = true
	if decl.Body == nil {
		symbol.block("missing_body", "the declaration has no Go body", &symbol.Location)
		symbol.Blocker.Feature = FeatureNoBody
	}
}

func (r *DiscoveryReport) probe(cfg packages.Config, ps, module []*packages.Package, detail blockerDetail) {
	audit := detail != firstBlocker
	dir := cfg.Dir
	var err error
	// The files may have changed since the header check. Never build SSA
	// from a load that only has export data for dependencies.
	if cfg.Mode&packages.NeedDeps == 0 {
		cfg.Mode |= packages.LoadAllSyntax
		var paths []string
		for _, p := range ps {
			paths = append(paths, p.PkgPath)
		}
		ps, err = loadPackages(&cfg, paths...)
	}
	byPath := make(map[string]int, len(ps))
	for i, p := range ps {
		byPath[relativePath(dir, p.PkgPath)] = i
	}
	prog, src := allPackages(ps)
	known := sourcesOf(ps, cfg)
	known.sources.module = module
	for i := range r.Packages {
		p := &r.Packages[i]
		if !slices.ContainsFunc(p.Symbols, detail.probes) {
			continue
		}
		index, ok := byPath[p.Package]
		if err != nil {
			p.Errors = []DiscoveryIssue{loadIssue(dir, p.Package, "", err.Error())}
		} else if !ok {
			p.Errors = []DiscoveryIssue{loadIssue(dir, p.Package, "", "package disappeared before SSA loading")}
		} else if p.Errors = packageIssues(dir, ps[index]); len(p.Errors) == 0 {
			if src[index] == nil {
				p.Errors = []DiscoveryIssue{loadIssue(dir, p.Package, "", "missing SSA package")}
			} else {
				r.Stats.SSAPackages++
				src[index].Build()
			}
		}
		if len(p.Errors) != 0 {
			p.Status, p.FailedStage = discoveryLoadError, "load"
		}
		for j := range p.Symbols {
			s := &p.Symbols[j]
			if s.Status != "" {
				continue
			}
			if p.Status == discoveryLoadError {
				s.FailedStage = "load"
				issue := p.Errors[0]
				s.Status, s.Blocker, s.NextAction = discoveryLoadError, &issue, issue.NextAction
				continue
			}
			r.Stats.Probes++
			var args []types.Type
			if s.Provenance == "explicit" {
				_, resolved, e := resolveSelector(ps[index].Types, s.ConcreteSelector)
				if e != nil {
					s.FailedStage = "signature"
					s.block("unsupported_type_parameters", e.Error(), &s.Location)
					s.Blocker.Feature = FeatureGeneric
					continue
				}
				args = resolved
			}
			s.FailedStage = "extraction"
			f := entryFunction(src[index], s.Selector)
			if f == nil {
				s.block("missing_body", "no SSA function found for the declaration", &s.Location)
				continue
			}
			prog, err := lowerNext(known, f, ps[index].TypesSizes, args...)
			if err != nil {
				s.explain(explainBlocker(dir, f.String(), err, "unsupported_extraction", &s.Location))
				if s.refused != nil && s.Blocker.Code == "unsupported_extraction" {
					s.FailedStage, s.SignatureSupported, s.Blocker = "signature", false, s.refused
				}
				continue
			}
			s.RecordOrigins(prog)
			s.FailedStage = "rendering"
			if _, err := Render(prog, "auto"); err != nil {
				s.explain(explainBlocker(dir, f.String(), err, "unsupported_rendering", &s.Location))
				continue
			}
			s.FailedStage = ""
			s.Status = discoveryCandidate
			s.BoundaryDomain = prog.BoundaryDomain()
			s.SkippedFields = prog.skippedAssumptions()
			s.UnknownCalls = unknownCallsNote(prog.UnknownCalls(), prog.NonNilInputs)
			s.RuleLimit = ruleLimit(prog)
			if s.RuleLimit != "" && prog.hasMemory() && usesPointers(f) {
				// A rule with a loop uses the model with pointers as values.
				g := newGraph(f.Prog, ps[index].TypesSizes)
				g.pointers = true
				if prog, err := g.checked(f, args...); err == nil {
					s.RuleLimit = ruleLimit(prog)
				}
			}
			name := strings.Map(func(r rune) rune {
				if 'a' <= r && r <= 'z' || 'A' <= r && r <= 'Z' || '0' <= r && r <= '9' {
					return r
				}
				return '-'
			}, path.Base(p.Package)+"-"+s.Selector)
			// A package can shadow uint64. Preserve the built-in default
			// rather than re-resolving that spelling to a different type.
			target := s.ConcreteSelector
			if s.Provenance == "default" && ps[index].Types.Scope().Lookup("uint64") != nil {
				target = s.Selector
			}
			s.NextAction = fmt.Sprintf("Scaffold a property with `vergo add %s --name %s`.", shellWord(p.Package+":"+target), strings.Trim(name, "-"))
		}
	}
	if !audit || err != nil {
		return
	}
	if detail == everyBlocker {
		r.searchBlockers(cfg, ps, byPath)
		return
	}
	// Audit after every probe. Building more SSA bodies can change how the
	// compiler describes a callee that it rejects.
	auditor := newAuditor(dir, prog, ps)
	for i := range r.Packages {
		p := &r.Packages[i]
		if p.Status == discoveryLoadError {
			continue
		}
		for j := range p.Symbols {
			if s := &p.Symbols[j]; s.Status == discoveryBlocked {
				s.Blockers = auditor.symbol(entryFunction(src[byPath[p.Package]], s.Selector), s)
			}
		}
	}
}

// searchBlockers looks for everything that blocks each symbol. It comes after
// all models, because it changes the syntax while it works.
func (r *DiscoveryReport) searchBlockers(cfg packages.Config, ps []*packages.Package, byPath map[string]int) {
	b := newBlockerSearch(cfg)
	for i := range r.Packages {
		p := &r.Packages[i]
		if p.Status == discoveryLoadError {
			continue
		}
		loaded := ps[byPath[p.Package]]
		for j := range p.Symbols {
			s := &p.Symbols[j]
			if s.Status != discoveryBlocked {
				continue
			}
			first := Blocker{Fix: Fix(cmp.Or(string(s.Blocker.Feature), string(FixUntagged))), Message: s.Blocker.Message, Location: s.Blocker.Location, Source: sourceCompiler}
			if decl := functionDeclaration(loaded, s.Selector); decl != nil && s.Blocker.Code != "unselectable_declaration" {
				var args []types.Type
				if s.Provenance == "explicit" {
					_, args, _ = resolveSelector(loaded.Types, s.ConcreteSelector)
				}
				s.Blockers, s.Complete = b.list(loaded, decl, false, args...)
			}
			if len(s.Blockers) == 0 {
				s.Blockers, s.Complete = []Blocker{first}, false
			}
		}
	}
}

func (s *DiscoveredSymbol) block(code, message string, location *Location) {
	at := s.Location
	if location != nil {
		at = *location
	}
	action := "Select another entry point or review the reported limitation."
	s.Status, s.NextAction = discoveryBlocked, action
	s.Blocker = &DiscoveryIssue{Code: code, Message: message, Location: &at, NextAction: action}
}

func (s *DiscoveredSymbol) explain(issue DiscoveryIssue) {
	s.block(issue.Code, issue.Message, issue.Location)
	s.Blocker.Feature = issue.Feature
}

// ruleLimit says when a rule with a loop of its own cannot call a function
// that scan accepts, because the natural rule about it often has a loop. It
// follows what compositionCall and allowsHelper let an ordinary loop call.
func ruleLimit(p *Program) string {
	receiver := p.ReadOnlyReceiver || p.WritableReceiver // The rule keeps the struct in a variable.
	limited := func(t string) bool {
		return !p.readableValue(t) && !(receiver && (t == p.Inputs[0] || isArray(t)))
	}
	if !p.hasMemory() && !(receiver && summarizeEffects(p).MayExhaust && !p.plainValue(p.Inputs[0])) && !slices.ContainsFunc(slices.Concat(p.Inputs, p.Results), limited) {
		return ""
	}
	return "A rule that has a loop of its own cannot call it yet."
}

func compareLocations(a, b Location) int {
	return cmp.Or(cmp.Compare(a.File, b.File), cmp.Compare(a.Line, b.Line), cmp.Compare(a.Column, b.Column))
}

func discoveryLocation(dir string, pos token.Position, origin string) *Location {
	if pos.Filename == "" {
		return nil
	}
	return &Location{File: relativePath(dir, pos.Filename), Line: pos.Line, Column: pos.Column, Origin: origin}
}

func relativePath(dir, name string) string {
	if filepath.IsAbs(name) {
		if rel, err := filepath.Rel(dir, name); err == nil {
			name = rel
		}
	}
	return filepath.ToSlash(name)
}

func shellWord(word string) string {
	if !strings.ContainsAny(word, " \t\n'\"()<>[]{};&|*?$`\\#!~") {
		return word
	}
	return "'" + strings.ReplaceAll(word, "'", "'\\''") + "'"
}
