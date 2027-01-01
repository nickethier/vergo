package core

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"path/filepath"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/gotarget"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// Load builds one SSA graph in the selected Go build context, including
// source for imported functions. Only packages on a direct call path need
// their SSA bodies built. No function names or specification IDs select a
// lowering. Explicit type arguments override the historical uint64 defaults.
func Load(dir, pkg, fn string) (*Program, error) {
	roots, err := LoadRoots(dir, pkg, []string{fn})
	if err != nil {
		return nil, err
	}
	return roots[0], nil
}

// LoadRoots builds SSA once so independent entry points share a type universe.
func LoadRoots(dir, pkg string, names []string) ([]*Program, error) {
	roots, _, err := InspectRoots(dir, pkg, names)
	return roots, err
}

// InspectRoots also reports the first failed stage for authoring diagnostics.
func InspectRoots(dir, pkg string, names []string) ([]*Program, string, error) {
	return inspectRoots(dir, pkg, names, lowerNext)
}

type rootLowering func(*errorSources, *ssa.Function, types.Sizes, ...types.Type) (*Program, error)

// LoadEach loads several functions like LoadRoots, but reports a function that
// has no model in errs instead of giving up on the others.
func LoadEach(dir, pkg string, names []string) (roots []*Program, errs []error, err error) {
	errs = make([]error, len(names))
	i := 0
	roots, _, err = inspectRoots(dir, pkg, names, func(known *errorSources, f *ssa.Function, sizes types.Sizes, args ...types.Type) (*Program, error) {
		p, err := lowerNext(known, f, sizes, args...)
		errs[i] = err
		i++
		return p, nil
	})
	return roots, errs, err
}

// LoadRootsFor uses the same explicit platform as the build evidence.
func LoadRootsFor(dir, pkg string, names []string, platform gotarget.Platform) ([]*Program, error) {
	roots, _, err := inspectRootsFor(dir, pkg, names, lowerNext, platform)
	return roots, err
}

func inspectRoots(dir, pkg string, names []string, lower rootLowering) ([]*Program, string, error) {
	return inspectRootsFor(dir, pkg, names, lower, "")
}

func inspectRootsFor(dir, pkg string, names []string, lower rootLowering, platform gotarget.Platform) ([]*Program, string, error) {
	if len(names) == 0 {
		return nil, "load", fmt.Errorf("missing entry point")
	}
	cfg := packageConfigFor(dir, platform)
	cfg.Mode = packages.LoadAllSyntax
	ps, err := loadPackages(&cfg, pkg)
	if err != nil {
		return nil, "load", err
	}
	if len(ps) != 1 {
		return nil, "load", fmt.Errorf("%q: expected one package, got %d", pkg, len(ps))
	}
	p := ps[0]
	if len(p.Errors) != 0 {
		return nil, "load", p.Errors[0]
	}
	if p.IllTyped || p.Types == nil || p.TypesSizes == nil {
		return nil, "load", fmt.Errorf("%s: missing or invalid types", pkg)
	}
	_, src := allPackages(ps)
	src[0].Build()
	roots := make([]*Program, 0, len(names))
	known := sourcesOf(ps, cfg)
	for _, fn := range names {
		name, args, err := resolveSelector(p.Types, fn)
		if err != nil {
			return nil, "signature", err
		}
		f := entryFunction(src[0], name)
		if f == nil {
			return nil, "signature", fmt.Errorf("%s: missing function %q", p.PkgPath, fn)
		}
		out, err := lower(known, f, p.TypesSizes, args...)
		if err != nil {
			// Classify errors using the same preflight as scan. Do not
			// use the preflight to decide what the compiler accepts.
			if symbols := packageSymbols(dir, p, fn, true); len(symbols) == 1 && symbols[0].Blocker != nil {
				return nil, "signature", err
			}
			return nil, "extraction", err
		}
		roots = append(roots, out)
	}
	return roots, "", nil
}

func packageConfig(dir string) packages.Config {
	return packageConfigFor(dir, "")
}

func packageConfigFor(dir string, platform gotarget.Platform) packages.Config {
	return packages.Config{Dir: dir, Env: append(platform.Environ(), "GOPACKAGESDRIVER=off")}
}

func entryFunction(p *ssa.Package, selector string) *ssa.Function {
	receiver, method, ok := strings.Cut(selector, ".")
	if !ok {
		return p.Func(selector)
	}
	if obj, ok := p.Pkg.Scope().Lookup(receiver).(*types.TypeName); ok && !obj.IsAlias() {
		if t, ok := obj.Type().(*types.Named); ok {
			for m := range t.Methods() {
				if m.Name() == method {
					return p.Prog.FuncValue(m)
				}
			}
		}
	}
	return nil
}

func lowerRoot(f *ssa.Function, sizes types.Sizes, args ...types.Type) (p *Program, err error) {
	return lowerNext(newErrorSources(), f, sizes, args...)
}

// lowerNext is lowerRoot for one of many functions of a program.
func lowerNext(known *errorSources, f *ssa.Function, sizes types.Sizes, args ...types.Type) (p *Program, err error) {
	defer blockCrash(&p, &err)
	g := newGraph(f.Prog, sizes)
	g.errors = known.next()
	defer g.errors.code.release()
	if p, err = g.root(f, args...); err != nil {
		return g.withNils(f, err, args...)
	}
	return p, nil
}

// blockCrash turns a crash into an ordinary reason to reject one function, so
// that it does not end the scan of every other one.
func blockCrash(p **Program, err *error) {
	if r := recover(); r != nil {
		*p, *err = nil, fmt.Errorf("%w (%v)", errCompilerCrash, r)
	}
}

const crashMessage = "Vergo crashed on this function, which is an error in Vergo itself"

var errCompilerCrash = errors.New(crashMessage)

func newGraph(prog *ssa.Program, sizes types.Sizes) *graph {
	g := &graph{bits: int(8 * sizes.Sizeof(types.Typ[types.Int])), program: prog, errors: newErrorSources(), askedNil: new(bool)}
	return g.fresh()
}

// fresh starts another root that shares only facts about the source.
func (g *graph) fresh() *graph {
	return &graph{bits: g.bits, zones: g.zones, program: g.program, errors: g.errors, askedNil: g.askedNil, nilLists: g.nilLists, unknown: g.unknown, loggers: g.loggers, linked: g.linked, older: g.older, newer: g.newer, inlined: g.inlined, meetsNode: g.meetsNode, meetsOpaque: g.meetsOpaque, active: map[*ssa.Function]bool{}}
}

// root leaves out what code stores in skipped fields only in a function that has
// no other model, so that this changes no earlier one. For a rule, it makes no
// difference what the model leaves out.
func (g *graph) root(f *ssa.Function, args ...types.Type) (*Program, error) {
	if g.rule || g.older || g.newer != nil {
		return g.outside(f, args...)
	}
	differs := false
	g.newer = &differs
	p, err := g.outside(f, args...)
	if err != nil || !differs {
		return p, err
	}
	h := g.fresh()
	h.pointers, h.values, h.copied, h.variants, h.older, h.newer = g.pointers, g.values, g.copied, g.variants, true, nil
	if q, other := h.outside(f, args...); other == nil {
		return q, nil
	}
	return p, nil
}

// outside models calls to unknown code only in a function that has no other
// model, so that this changes no earlier one.
func (g *graph) outside(f *ssa.Function, args ...types.Type) (*Program, error) {
	if g.unknown == nil && callsHole(f) {
		g.unknown, g.loggers = f, usesLogger(f) // No other model has holes.
	}
	p, err := g.known(f, args...)
	if err == nil || g.unknown != nil || g.pointers || g.values || g.copied || !callsUnknown(f) {
		return p, err
	}
	h := g.fresh()
	h.rule, h.unknown, h.loggers, h.plainCalls = g.rule, f, usesLogger(f), g.plainCalls
	q, other := h.known(f, args...)
	if other == nil {
		return q, nil
	}
	return nil, moreTelling(f, err, other)
}

// known tries the function as it is, then a copy without function values, and
// then one that has no generic functions either.
func (g *graph) known(f *ssa.Function, args ...types.Type) (*Program, error) {
	p, err := g.direct(f, args...)
	if err == nil || g.pointers || g.values || g.copied {
		return p, err
	}
	if p, err = g.copyRoot(f, err); err == nil {
		return p, nil
	}
	p, err = g.copyGeneric(f, err, args)
	if err != nil {
		if q, other := g.ownedRoot(f); q != nil && other == nil {
			return q, nil
		}
		if q := g.lastRoot(f, args, err); q != nil {
			return q, nil
		}
		if q, other := g.handedRoot(f); q != nil && other == nil {
			return q, nil
		}
		if q := g.listRoot(f, args, err); q != nil {
			return q, nil
		}
		if p, err = g.withLists(f, err, args); err != nil {
			p, err = g.withSmallSteps(f, err, args)
		}
		if err != nil {
			if q, other := g.unfoldedRoot(f); q != nil && other == nil {
				return q, nil
			}
		}
	}
	return p, err
}

// copyRoot lowers a copy of f without function values. err says why f itself
// has no model.
func (g *graph) copyRoot(f *ssa.Function, err error) (*Program, error) {
	first := g.unknown != nil
	p, again, problem := g.copyRootWith(f, err, first)
	if problem != nil && again {
		if q, _, other := g.copyRootWith(f, err, !first); other == nil {
			return q, nil
		}
	}
	return p, problem
}

// copyRootWith also says whether the copy depends on shares, see allHanded.
func (g *graph) copyRootWith(f *ssa.Function, err error, shares bool) (p *Program, again bool, problem error) {
	other, elements, problem := g.specialized(f, false, moreCopies{shares: shares}, nil, false)
	again = elements.shares
	var held lockError
	if errors.As(problem, &held) {
		return nil, again, problem
	}
	partsOnly := !g.followsFunctions(f)
	if partsOnly && elements.refused != nil && stopsAtElement(err) && sameLine(err, elements.refused) {
		err = elements.refused // It says why the address of an element is unsupported.
	}
	if problem != nil && !partsOnly {
		return nil, again, problem
	}
	if other == nil {
		return nil, again, err
	}
	q, problem := g.lowerCopy(f, other, elements, false, moreCopies{shares: shares}, nil)
	if problem == nil {
		elements.record(q)
		if err := elements.check(q, f.Prog.Fset); err != nil {
			return nil, again, err
		}
	}
	if problem != nil && partsOnly && !laterLine(err, problem) {
		if elements.refused == nil && stopsAtElement(err) {
			return nil, again, atElement(err, problem) // The copy got past the address of the element.
		}
		return nil, again, err // The error of the original names the code that the user wrote.
	}
	return q, again, problem
}

// lowerCopy lowers a copy of f. If the copy has many branches about functions,
// it first tries one that is smaller.
func (g *graph) lowerCopy(f, other *ssa.Function, about elementCalls, generic bool, more moreCopies, args []types.Type) (*Program, error) {
	if about.large {
		if small, _, err := g.specialized(f, generic, more, args, true); small != nil && err == nil {
			h := g.fresh()
			h.rule, h.copied, h.inlined = g.rule, true, more.flat
			if p, err := h.direct(small); err == nil {
				return p, nil
			}
		}
	}
	if about.failed != nil {
		return nil, about.failed
	}
	h := g.fresh()
	h.rule, h.copied, h.inlined = g.rule, true, more.flat
	p, err := h.direct(other)
	if err != nil {
		g.failed[about.print] = failedCopy{other, err}
	}
	return p, err
}

// stopsAtElement reports whether the root itself has an address of an element
// that Vergo does not follow.
func stopsAtElement(err error) bool {
	var a *instructionError
	return errors.As(err, &a) && errors.Is(a, errAddress)
}

// atElement gives the problem of a copy the place of the original error, if it
// has none.
func atElement(original, problem error) error {
	var a, b *instructionError
	if errors.As(problem, &b) || !errors.As(original, &a) {
		return problem
	}
	_, msg, ok := strings.Cut(problem.Error(), ": ")
	if !ok {
		return original
	}
	e := *a
	e.message = msg
	e.cause = problem
	return &e
}

func sameLine(a, b error) bool {
	var x, y *instructionError
	return errors.As(a, &x) && errors.As(b, &y) && x.position.Filename == y.position.Filename && x.position.Line == y.position.Line
}

// laterLine reports whether the copy got past the line that stopped the original.
func laterLine(original, copied error) bool {
	var a, b *instructionError
	return errors.As(original, &a) && errors.As(copied, &b) && b.position.Filename == a.position.Filename && b.position.Line > a.position.Line
}

// direct tries the model that describes writes first. It uses the others only for
// a function that this model rejects, so that they change no earlier model. An
// attempt with lists and trees would repeat the others if none of them met a type
// that it treats differently.
func (g *graph) direct(f *ssa.Function, args ...types.Type) (*Program, error) {
	outer, meets := g.meetsNode, false
	g.meetsNode = &meets
	p, err := g.unlinked(f, args...)
	if g.meetsNode = outer; meets {
		noteMet(outer)
	}
	if err == nil || g.linked || g.pointers || g.unknown != nil || !meets || !usesLinked(f) {
		return p, err
	}
	h := g.fresh()
	h.rule, h.copied, h.linked = g.rule, g.copied, true
	q, other := h.unlinked(f, args...)
	if other != nil && !errors.Is(err, errUnmodeled) {
		return nil, err
	}
	return q, other
}

// unlinked is direct without another attempt that gives lists and trees a model.
func (g *graph) unlinked(f *ssa.Function, args ...types.Type) (*Program, error) {
	p, err := g.checked(f, args...)
	if err == nil || g.pointers {
		return p, err
	}
	p, err = g.fallback(f, err, args...)
	if err == nil {
		return p, nil
	}
	p, err = g.withInterfaces(f, err, args...)
	if err != nil && g.rule && errors.Is(err, errIdentity) && g.errors.sources.safeErrors() {
		h := g.fresh()
		h.rule, h.copied, h.identities = true, g.copied, true
		if q, other := h.withInterfaces(f, err, args...); other == nil && !q.untrackedErrors() {
			return q, nil
		}
	}
	if err == nil || !g.asksText && !asksText(err) || !g.errors.sources.knowsErrors(g.program) {
		return p, err
	}
	h := g.fresh()
	h.rule, h.copied, h.texts = g.rule, g.copied, true
	return h.withInterfaces(f, err, args...)
}

// withInterfaces tries the models with interfaces as values. err says why the
// others failed.
func (g *graph) withInterfaces(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	// The last attempts also trust that other packages add no types. Errors are
	// flags as long as that is enough.
	var asked, plain *variantSet
	var trusts, asks [2]bool // whether trust and answers matter, without and with the other
	start := 0
	if g.texts || g.identities {
		start, trusts, asks = 2, [2]bool{true, true}, [2]bool{true, true}
	}
	for i := start; i < 4; i++ {
		trust, answers := i%2 == 1, i >= 2
		if trust && !trusts[i/2] {
			asks[1] = asks[0]
			continue
		}
		if answers && !asks[i%2] {
			trusts[1] = trusts[0]
			continue
		}
		set, more, questions := g.interfaceTypes(f, trust, answers)
		if !trust {
			trusts[i/2] = more
		}
		if !answers {
			asks[i%2] = questions
		}
		switch i {
		case 0:
			plain = set
		case 2:
			asked = set
		}
		if set == nil || trust && len(set.trusted)+len(set.foreign) == 0 {
			continue
		}
		if trust && i > start {
			if first := []*variantSet{plain, asked}[i/2]; !first.trustMatters(set) {
				continue // It would fail in the same way.
			}
		}
		h := g.fresh()
		h.rule, h.pointers, h.variants = g.rule, true, set
		if answers {
			h.errors = h.errors.withAnswers()
			if problem := h.checkQuestions(); problem != "" {
				err = &instructionError{position: f.Prog.Fset.PositionFor(f.Pos(), false), code: "unsupported_operation", message: problem, feature: FeatureError}
				continue
			}
		}
		q, other := h.checked(f, args...)
		if other == nil {
			return q, nil
		}
		if apart := set.apartFromHolders(other); apart != nil {
			again := g.fresh()
			again.rule, again.pointers, again.variants, again.errors = g.rule, true, apart, h.errors
			q, second := again.checked(f, args...)
			if second == nil {
				return q, nil
			}
			// The second error says more if it got past the field. It says less if the
			// code needs the type that has the field.
			if !errors.Is(second, errInterfaceType) {
				err, other = second, second
			}
		}
		g.asksText = g.asksText || asksText(other)
		// A result that has no model either says less than the instruction that
		// made it.
		if answers || interfaceFeature(f, err) && !errors.Is(other, errResult) {
			err = other
		}
	}
	if q, other := g.answered(f, asked, args...); other == nil {
		return q, nil
	}
	return g.storesInterfaces(f, plain, err, args...)
}

// storesInterfaces tries a model in which functions can change structs that they
// lend to each other, and maps in them can hold interfaces. Pointers are no
// values in it. err says why the other attempts failed.
func (g *graph) storesInterfaces(f *ssa.Function, set *variantSet, err error, args ...types.Type) (*Program, error) {
	if set == nil || !set.writes {
		return nil, err
	}
	h := g.fresh()
	if concrete, undo := knownInterfaces(f); concrete != nil {
		defer undo()
		h.readOnly.concrete = concrete
	}
	h.rule, h.variants = g.rule, set
	p, other := h.checked(f, args...)
	if other == nil {
		return p, nil
	}
	if stopsAtInterface(err) {
		return nil, other
	}
	return nil, err
}

// stopsAtInterface reports whether err is about a map or a field that can hold
// interfaces.
func stopsAtInterface(err error) bool {
	return errors.Is(err, errMapField) || errors.Is(err, errMapTarget)
}

// answered tries a model in which errors have answers and functions can still
// change structs that they lend to each other. Pointers are no values in it.
func (g *graph) answered(f *ssa.Function, set *variantSet, args ...types.Type) (*Program, error) {
	if set == nil || !set.writes {
		return nil, errors.New("another model covers this")
	}
	h := g.fresh()
	if concrete, undo := knownInterfaces(f); concrete != nil {
		defer undo()
		h.readOnly.concrete = concrete
	}
	h.rule, h.variants = g.rule, set
	h.errors = h.errors.withAnswers()
	if problem := h.checkQuestions(); problem != "" {
		return nil, errors.New(problem)
	}
	p, err := h.checked(f, args...)
	if err == nil {
		return p, nil
	}
	g.asksText = g.asksText || asksText(err)
	// A field of another interface type can also have no model.
	other := g.fresh()
	other.rule, other.variants, other.errors, other.readOnly.concrete = g.rule, set.errorsOnly(), h.errors, h.readOnly.concrete
	if q, second := other.checked(f, args...); second == nil {
		return q, nil
	}
	return nil, err
}

// fallback tries the models without interfaces as values. err says why the
// first one failed.
func (g *graph) fallback(f *ssa.Function, err error, args ...types.Type) (*Program, error) {
	if concrete, undo := knownInterfaces(f); concrete != nil {
		defer undo()
		h := g.fresh()
		h.rule, h.readOnly.concrete = g.rule, concrete
		return h.checked(f, args...)
	}
	refused := g.refused
	if usesPointers(f) {
		h := g.fresh()
		h.rule, h.pointers = g.rule, true
		q, other := h.checked(f, args...)
		if other == nil {
			return q, nil
		}
		if !refusesHeldMap(err) && (refused || saysHandedOver(other) || g.unknown != nil && errors.Is(err, errOutsideResult) || errors.Is(other, errMapChanged)) {
			err = other
		}
	}
	// This model has no nil. Its report says so, but the result for a rule, or
	// for a function that looks for nil, would leave out a case that matters.
	if borrowsStruct(f) && !g.rule && receiverTest(f) == nil {
		h := g.fresh()
		h.lends = true
		if q, other := h.checked(f, args...); other == nil {
			return q, nil
		}
	}
	return nil, err
}

func (g *graph) checked(f *ssa.Function, args ...types.Type) (*Program, error) {
	g.start = f
	if g.nilLists {
		g.nils = g.code().nilPlan(f)
	}
	outer, meets := g.meetsOpaque, false
	g.meetsOpaque = &meets
	p, err := g.lower(f, false, args...)
	if meets {
		noteMet(outer)
	}
	if err == nil && g.variants != nil {
		g.variants.partly = true // Validate and the checks below look at every interface.
	}
	if err == nil && g.unknown != nil && !hasHoles(f.Prog) {
		err = p.threadWorld(true, map[*Program]bool{})
	}
	if err != nil {
		*g.askedNil = *g.askedNil || asksNil(err)
		if p, err = g.withMapFields(f, err, args...); err == nil {
			return p, nil
		}
		if p, err = g.withPartFields(f, err, args...); err == nil {
			return p, nil
		}
		if p, err = g.withInnerMaps(f, err, args...); err == nil {
			return p, nil
		}
		return g.withOpaqueMaps(f, err, args...)
	}
	if err := g.loudValue(); err != nil {
		return nil, err
	}
	if g.outsideError && g.loudError != nil {
		return nil, g.loudError
	}
	if g.panickyError && g.message != nil {
		return nil, g.message
	}
	if g.outsideError {
		p.Erased |= erasedOutside
	}
	if p.overwritesElement(g.elements, map[*Program]bool{}) {
		return nil, fmt.Errorf("%s: %s", f, elementOverwritten)
	}
	if g.rule {
		p.keepKnownLoop()
	}
	if err := Validate(p); err != nil {
		if !p.giveOwnFuel() {
			return nil, fmt.Errorf("%s: %w", f, g.nils.missed(err))
		}
		if other := Validate(p); other != nil {
			if !errors.Is(other, errOwnFuel) {
				err = other // The calls are fine, but something else is not.
			}
			return nil, fmt.Errorf("%s: %w", f, g.nils.missed(err))
		}
		if name := p.tooLarge(); name != "" {
			return nil, &instructionError{position: f.Prog.Fset.PositionFor(f.Pos(), false), code: "unsupported_callee", message: fmt.Sprintf("the model of %s is too large for Lean to check", name), feature: FeatureCall, cause: errLimit}
		}
	}
	p.Variadic = f.Signature.Variadic()
	if err := p.checkProducts(g.errors.sources); err != nil {
		return nil, fmt.Errorf("%s: %w", f, err)
	}
	return p, nil
}

type graph struct {
	copied      bool          // the root is a copy made by specialized
	small       bool          // copies have code after branches in functions of its own, see long_branches.go
	lists       bool          // copies follow calls that return lists of functions, see returned_lists.go
	inlined     bool          // the copy has the code of functions that change a local struct, see repeats
	owned       bool          // the root is in a package made by ownedRoot
	zones       bool          // locations have a model, see time_zones.go
	unknown     *ssa.Function // the root, if calls to unknown code have a model
	loggers     bool          // Loggers from outside have a model too.
	calls       int           // how many calls have a number until the tree is complete
	lends       bool          // the root borrows the struct behind its first parameter
	frameDepth  int
	bits        int
	program     *ssa.Program
	errors      *errorSources
	fixed       map[*ssa.Function][]*Expr               // constant arguments of the function being entered
	functions   map[*ssa.Function]map[int]*ssa.Function // its arguments that are known functions
	refs        map[ssa.Value]*staticRef                // pointers into fixed slices, modeled as positions
	refResults  map[*Program]*staticRef                 // functions that return such a pointer
	statics     map[ssa.Value]*staticArg                // parameters that lead to fixed memory
	lent        map[*ssa.Parameter]bool                 // parameters that hold a part of a local array
	active      map[*ssa.Function]bool
	work        expansionWork
	readOnly    readOnlyAnalysis
	zoneChecked map[*ssa.Package]bool
	skips       *skipSet
	identities  bool                     // compare two errors of unknown type
	texts       bool                     // Errors have messages, see error_texts.go.
	plainCalls  bool                     // A copy of lastRoot failed for a call of one of plainCalls.
	asksText    bool                     // A model without them failed for that reason.
	askedNil    *bool                    // A model without nil failed for that reason.
	nilLists    bool                     // Lists and maps can be nil, see nil_lists.go.
	nils        *nilPlan                 // where they say so
	linked      bool                     // Pointers can lead to lists and trees, see linked.go.
	values      bool                     // Model slices of uint64 as values, without their storage.
	pointers    bool                     // Pointers are values.
	variants    *variantSet              // Interfaces are values. Only with pointers.
	elements    map[string]bool          // types of the slices whose elements have pointers
	nilable     bool                     // A pointer in the memory of the root can be nil.
	refused     bool                     // Only the other model has pointers that may be nil or shared.
	missedMap   bool                     // a struct in the graph has a map without a model
	fieldMaps   bool                     // Structs can hold maps, see mapField.
	start       *ssa.Function            // the root itself, which can be a copy of the one in unknown
	handedOver  bool                     // checkHandovers accepted the graph
	missedPart  bool                     // Code uses a skipped field that fieldParts would model.
	older       bool                     // see fieldRules
	newer       *bool                    // see fieldRules
	meetsNode   *bool                    // see fieldRules
	meetsOpaque *bool                    // see fieldRules
	fieldParts  bool                     // Structs can hold lists and maps of structs that have skipped fields.
	printer     *copyPrinter             // of the copies that known makes
	failed      map[copyPrint]failedCopy // those without a model
	triedOpaque bool                     // withOpaqueMaps has made its attempt.
	opaqueMaps  bool                     // Maps can have elements without a model. See opaqueMap.
	heldMaps    bool                     // Methods can write to them, see held_maps.go.
	innerMaps   bool                     // Maps in maps can change too, see inner_maps.go.
	pointerRoot bool                     // what skips assumes about the root
	codeParams  map[ssa.Value]types.Type // error parameters that hold integers
	// fmt.Errorf gets an error whose type nothing shows, and the methods of an
	// error that the graph makes may do more than build a string.
	outsideError bool
	loudError    *instructionError
	panickyError bool              // The Error method of an error that the graph makes can panic.
	message      *instructionError // Some code calls an Error method itself, and not fmt.
	// fmt prints a value whose type nothing shows. It can be any that the graph
	// puts into an interface.
	printsOutside bool
	lowered       []*lowering
	rule          bool // The root is a Go rule, so no published proof depends on its layout.
}

func (g *graph) fieldRules() fieldRules {
	return fieldRules{zones: g.zones, maps: g.fieldMaps, bareMaps: g.opaqueMaps, unknown: g.unknown != nil, loggers: g.loggers, parts: g.fieldParts, older: g.older, newer: g.newer, meetsNode: g.meetsNode, meetsOpaque: g.meetsOpaque, variants: g.variants}
}

type bindings map[ssa.Value]*Expr

type lowering struct {
	innerPlaces []innerPlace
	resume      frameContinuation[bindings, frameResult]
	joins       map[*ssa.BasicBlock]*join
	messages    map[ssa.Value]bool
	errorf      *errorfCalls
	factoryCode map[*ssa.Extract]*callable
	tailRoot    *ssa.Function
	callback    *callable
	projection  map[*ssa.MakeMap]ssa.Value
	keepsMap    bool // A loop keeps the contents of a map, see builtMap.
	boxes       map[*Expr]interfaceBox
	outer       []string // the structs around the one whose fields record looks at
	*graph
	f           *ssa.Function
	p           *Program
	types       map[types.Type]types.Type
	specialized *types.Signature
	callees     map[*ssa.Function]int
	// fold holds what the constant arguments of this unit leave of its body, and
	// fixedCallees the units made for the constant arguments of its calls.
	fold         *folding
	fixedCallees map[string]int
	functions    map[ssa.Value]*ssa.Function // parameters that are known functions
	header       *ssa.BasicBlock
	phis         []*ssa.Phi
	loops        *loopPlan
	locals       map[ssa.Value]string
	carried      []ssa.Value
	borrow       *ssa.Parameter
	readOnly     *ssa.Parameter
	// receiverStores holds the fields that a writing method can change.
	receiverStores [][]int
	structs        map[ssa.Value]int        // local structs whose pointer methods are called
	loads          map[ssa.Value]*ssa.UnOp  // see followed
	facts          []errorFact              // what the path says about errors
	initializers   map[ssa.Instruction]bool // set skipped fields only
	ignored        map[ssa.Value]bool       // pointers that go only into skipped fields
	errorStructs   map[ssa.Instruction]bool // fill structs that only become errors
	codes          map[ssa.Value]types.Type // errors that are integers inside the unit
	copies         map[ssa.Instruction]*stringCopy
	byteArrays     map[*ssa.Alloc]bool
	lentText       *Expr                   // the input for a part of a local array of the caller
	shared         map[*ssa.Alloc]bool     // local structs whose address becomes a pointer value
	stillHolds     map[ssa.Value]bool      // see stillHeld
	heldSlices     map[string]heldSlice    // see held
	kept           map[*ssa.IndexAddr]bool // elements whose address becomes a pointer value
	entryFacts     []errorFact             // what every way into a loop says about the arguments
	inStep         bool
	asked          []*Expr // the calls that errorStep makes
	decided        bool    // Some branch goes one way only, because the path knows its condition.
	enteredLoop    bool
	objects        []int
	store          *snapshotStore
	beforeCheck    map[*Expr][]*Expr
	// Range lowers to a previous-index phi and an unconditional increment.
	// The normalized slot stores the new index before the length test.
	increment map[*ssa.Phi]*ssa.BinOp
	headerEnv bindings
	// visits holds the map inputs that a range loop or a call goes over. It is
	// nil where the body of a callee becomes part of the program.
	visits       map[ssa.Instruction][]*ssa.Parameter
	active, seen map[*ssa.BasicBlock]bool
}

func specialize(n int) []types.Type {
	u := types.Typ[types.Uint64]
	switch n {
	case 1:
		return []types.Type{u}
	case 2:
		return []types.Type{types.NewSlice(u), u}
	}
	return nil
}

func (l *lowering) specialize(sig *types.Signature, ts ...types.Type) error {
	n := sig.TypeParams().Len()
	if ts == nil {
		if n == 0 {
			return nil
		}
		ts = defaultArguments(sig)
		if ts == nil {
			ts = specialize(n)
		}
	}
	if ts == nil {
		return fmt.Errorf("unsupported type parameters")
	}
	if len(ts) != n || n == 0 {
		return fmt.Errorf("expected %d type arguments, got %d", n, len(ts))
	}
	for _, arg := range ts {
		if !concreteArgument(arg) {
			return fmt.Errorf("unsupported type argument %s", arg)
		}
	}
	concrete, err := types.Instantiate(nil, sig, ts, true)
	if err != nil {
		return err
	}
	l.specialized = concrete.(*types.Signature)
	l.types = make(map[types.Type]types.Type, n)
	for i, t := range ts {
		l.types[sig.TypeParams().At(i)] = t
	}
	return nil
}

func (l *lowering) resolve(t types.Type) types.Type {
	t = types.Unalias(t)
	if actual := l.types[t]; actual != nil {
		return actual
	}
	switch x := t.(type) {
	case *types.Named:
		// The origin SSA can forward a named composite such as Block[T].
		// Preserve its declaration and instantiate the substituted arguments
		// so both the underlying element width and evidence are concrete.
		if len(l.types) == 0 || x.TypeArgs().Len() == 0 {
			return t
		}
		args := make([]types.Type, x.TypeArgs().Len())
		for i := range args {
			args[i] = l.resolve(x.TypeArgs().At(i))
		}
		// SSA has already type checked this instantiation, and specialize
		// checked the substitution against the caller's constraints.
		actual, _ := types.Instantiate(nil, x.Origin(), args, false)
		return actual
	case *types.Slice:
		return types.NewSlice(l.resolve(x.Elem()))
	case *types.Map:
		return types.NewMap(l.resolve(x.Key()), l.resolve(x.Elem()))
	case *types.Array:
		return types.NewArray(l.resolve(x.Elem()), x.Len())
	case *types.Pointer:
		return types.NewPointer(l.resolve(x.Elem()))
	}
	return t
}

func (l *lowering) typ(t types.Type) string {
	actual := types.Default(l.resolve(t))
	if isError(actual) && (l.graph == nil || !l.answers()) {
		return errorFlag
	}
	if typ := primitive(actual); typ != "" {
		return typ
	}
	if l.graph.location(actual) {
		return locationWord
	}
	if l.graph != nil && l.unknown != nil && l.loggers && isLogger(actual) {
		return dependencyFlag
	}
	if l.graph != nil && l.pointers {
		if elem := valuePointer(actual); elem != nil {
			return l.pointerRecord(elem)
		}
	}
	if l.graph != nil && l.variants.covers(actual) {
		return l.variantRecord(actual)
	}
	if l.graph != nil && l.unknown != nil && isDependency(actual) {
		return dependencyFlag
	}
	return l.record(actual)
}

// argument also names slices of strings, Booleans, floating-point numbers and
// structs, which a struct field cannot have. It is empty for a type without a model.
func (l *lowering) argument(t types.Type) string {
	if typ := l.typ(t); typ != "" {
		return typ
	}
	var elem string
	switch u := types.Default(l.resolve(t)).Underlying().(type) {
	case *types.Slice:
		elem = l.typ(u.Elem())
	case *types.Map:
		key, elem := l.typ(u.Key()), l.argument(u.Elem())
		if l.graph != nil && l.innerMaps && isGoMap(u.Elem()) {
			elem = l.heldMapField(u.Elem())
		}
		if !l.p.mapElement(elem) {
			elem = l.opaque(u.Elem())
		}
		if !mapKey(key) || !l.p.mapElement(elem) {
			return ""
		}
		return "map[" + key + "]" + elem
	}
	if _, record := l.p.Records[elem]; !record && elem != "string" && elem != "bool" && !float(elem) && (elem != dependencyFlag || !dependencyList(l.resolve(t))) {
		return ""
	}
	return "[]" + elem
}

func primitive(actual types.Type) string {
	if actual == nil {
		return ""
	}
	if zoneHandle(actual) {
		return zoneType
	}
	switch seq := actual.Underlying().(type) {
	case *types.Slice:
		return collectionName("[]", seq.Elem())
	case *types.Array:
		return collectionName(fmt.Sprintf("[%d]", seq.Len()), seq.Elem())
	}
	if basic, ok := actual.Underlying().(*types.Basic); ok {
		// Use canonical names for byte and rune, including through named types.
		name := types.Typ[basic.Kind()].Name()
		if name == "string" || scalarType(name) {
			return name
		}
	}
	return ""
}

// Canonicalize byte and defined element types without recursively
// following named slices (a slice can contain its own named type).
func collectionName(prefix string, elem types.Type) string {
	if basic, ok := elem.Underlying().(*types.Basic); ok {
		name := prefix + types.Typ[basic.Kind()].Name()
		if isCollection(name) {
			return name
		}
	}
	return ""
}

type instructionError struct {
	cause         error
	position      token.Position
	message, code string
	feature       Feature
}

// Keep the reason for a retry separate from the text and location shown
// to the caller. errors.Is also finds it behind an unsupported callee.
func (e *instructionError) Unwrap() error { return e.cause }

func (e *instructionError) because(cause error) *instructionError {
	if e.cause != nil {
		cause = errors.Join(e.cause, cause)
	}
	e.cause = cause
	return e
}

func (e *instructionError) Error() string {
	at := e.position
	return fmt.Sprintf("%s:%d:%d: %s", filepath.Base(at.Filename), at.Line, at.Column, e.message)
}

func (l *lowering) fail(i ssa.Instruction, msg string) *instructionError {
	e := l.instructionFailure(i, msg)
	if mapOperand(i) {
		e.because(errMapType)
	}
	if c, ok := i.(*ssa.Call); ok && plainCall(c) {
		e.because(errPlainCall)
	}
	return e
}

func (l *lowering) instructionFailure(i ssa.Instruction, msg string) *instructionError {
	pos := i.Pos()
	if !pos.IsValid() {
		pos = l.f.Pos()
	}
	code := "unsupported_operation"
	if _, ok := i.(*ssa.Convert); ok && (msg == "unsupported SSA instruction" || msg == "unsupported conversion") {
		code = "unsupported_conversion"
		msg = "unsupported conversion"
	}
	if msg == "unsupported callee" {
		code = "unsupported_callee"
	}
	return &instructionError{position: l.f.Prog.Fset.PositionFor(pos, false), code: code, message: libraryNames.Replace(msg + ": " + describe(i)), feature: instructionFeature(i, msg)}
}

func valueReceiver(recv types.Type) (*types.Named, error) {
	t, ok := types.Unalias(recv).(*types.Named)
	if !ok || !packageType(t) && t.TypeParams().Len() != 0 {
		return nil, fmt.Errorf("expected a declared value receiver")
	}
	switch t.Underlying().(type) {
	case *types.Struct, *types.Map, *types.Slice:
		// The types of its elements and keys are checked with the other inputs.
		return t, nil
	}
	// A call copies a number or Boolean like any other argument.
	if typ := primitive(t); !packageType(t) || !scalarType(typ) && !isCollection(typ) {
		return nil, fmt.Errorf("expected struct, number, bool, string, slice, array or map receiver")
	}
	return t, nil
}

func (g *graph) lower(f *ssa.Function, borrowReceiver bool, typeArgs ...types.Type) (*Program, error) {
	return g.lowerBound(f, borrowReceiver, nil, nil, typeArgs...)
}

func (g *graph) lowerBound(f *ssa.Function, borrowReceiver bool, callback, literal *callable, typeArgs ...types.Type) (*Program, error) {
	if f.Pkg == nil || f.Parent() != nil && literal == nil {
		return nil, fmt.Errorf("%s: expected direct package function or value method", f)
	}
	if isTextCompare(f) {
		return g.compareTexts(f), nil
	}
	buildBody(f)
	if len(f.Blocks) == 0 {
		return nil, fmt.Errorf("%s: missing SSA body", f)
	}
	if boolToNumber(f) {
		return nil, fmt.Errorf("%s: the compiler replaces the body of this function", f)
	}
	if g.rule && g.pointers && len(g.active) != 0 && hasShortTime(f) {
		return g.lowerTime(f)
	}
	l := lowering{graph: g, f: f}
	sig := f.Signature
	if err := l.specialize(sig, typeArgs...); err != nil {
		return nil, fmt.Errorf("%s: %w", f, err)
	}
	if !borrowReceiver && len(g.active) == 0 && f.Synthetic == "" && !g.pointers && !g.lends && g.nils == nil {
		switch root := l.entryBoundary(sig); {
		case root.storage && !g.values:
			p, err := lowerStorage(f, g.bits)
			if err != nil {
				// A slice that the function builds may not need its capacity.
				other := g.fresh()
				other.values = true
				if q, valueErr := other.root(f, typeArgs...); valueErr == nil {
					return q, nil
				}
			}
			return p, err
		case root.mapElem != "":
			return l.lowerMaps(root.mapElem, root.mapRoots)
		case root.unwind && f.Recover != nil:
			return g.lowerUnwind(f)
		case root.records.elem != nil:
			return g.lowerRecords(f, root.records)
		case root.mapResult != nil:
			return nil, fmt.Errorf("%s: unsupported map result %s", f, root.mapResult.Type())
		}
	}
	if len(g.active) == 0 {
		g.skips = rootSkips(f, g.fieldRules())
		if g.pointers {
			g.skips = pointerSkips(g.fieldRules())
			g.skips.rule, g.skips.linked, g.skips.code = g.rule, g.linked, g.errors.code
			if g.unknown != nil {
				g.skips.outside = outsideStructs(f)
			}
		}
		g.pointerRoot = hasPointerReceiver(f.Signature)
	} else {
		g.skips = g.skips.with(newSkipSet(g.pointerRoot, g.fieldRules(), localStructTypes(f, f.Pkg, map[*ssa.Function]bool{})...))
	}
	if err := l.checkOpaque(); err != nil {
		return nil, err
	}
	g.missedMap = g.missedMap || g.skips != nil && g.skips.missed
	g.readOnly.skips = g.skips
	l.errorStructs = g.errorStructs(f)
	if err := g.skips.check(&l); err != nil {
		g.refused = g.refused || len(g.active) != 0 && len(resultStructs(f.Signature)) != 0
		return nil, err
	}
	name := f.Name()
	var snapshot *types.Named
	var writable bool
	if recv := f.Signature.Recv(); recv != nil && !borrowReceiver && len(f.Params) != 0 && g.statics[f.Params[0]] != nil {
		name = types.TypeString(derefType(recv.Type()), func(*types.Package) string { return "" }) + "." + name
	} else if recv != nil && !borrowReceiver {
		if f.Synthetic != "" {
			return nil, fmt.Errorf("%s: expected a declared value receiver on a struct", f)
		}
		var t *types.Named
		var err error
		if _, pointer := types.Unalias(recv.Type()).(*types.Pointer); pointer && g.pointers {
			if t, err = methodReceiver(f.Signature); err != nil {
				return nil, err
			}
		} else if pointer {
			writable = writesReceiver(f)
			if writable {
				t, err = methodReceiver(f.Signature)
			} else {
				t, err = g.readOnly.method(f)
				// The other methods run only on a receiver that the root, or
				// the assumption about it, says is non-nil.
				if test := receiverTest(f); err == nil && test != nil && (len(g.active) == 0 || g.nilable) {
					g.refused = true
					err = l.fail(test, "unsupported receiver use").because(errBorrow)
				}
			}
			if err != nil {
				return nil, err
			}
			snapshot = t
		} else {
			t, err = valueReceiver(recv.Type())
			if err != nil {
				return nil, fmt.Errorf("%s: %w", f, err)
			}
		}
		name = t.Obj().Name() + "." + name
	} else if !borrowReceiver && literal == nil && f.Pkg.Func(name) != f {
		return nil, fmt.Errorf("%s: expected direct package function", f)
	} else if (len(g.active) != 0 || g.lends) && !g.pointers && callback == nil && literal == nil && g.borrows(f) && !g.replaced(f, 0) && !g.skips.ignoresFirst(f) {
		var err error
		if writable = writesReceiver(f); writable {
			snapshot, err = g.readOnly.receiver(f)
		} else if snapshot, err = g.readOnly.method(f); err == nil && g.nilable && receiverTest(f) != nil {
			g.refused = true
			err = l.fail(receiverTest(f), "unsupported receiver use").because(errBorrow)
		}
		if err != nil {
			return nil, err
		}
	}
	if g.active[f] || len(g.active) >= 32 {
		return nil, refusal{fmt.Errorf("%s: recursive or excessively deep call", f), errLimit}
	}
	g.active[f] = true
	defer delete(g.active, f)
	p := &Program{Version: wireVersion(valueIR), Bits: g.bits, Package: f.Pkg.Pkg.Path(), Function: name, ReadOnlyReceiver: snapshot != nil && !writable, WritableReceiver: writable}
	p.ReturnsReceiver = writable && returnsReceiver(f)
	l.callback = callback
	l.p = p
	g.lowered = append(g.lowered, &l)
	if isCloneStand(f) {
		p.Erased |= erasedMapClone
	}
	p.Erased |= readTrust(f)
	if trustedSlices(f.Syntax()) {
		p.Erased |= erasedSlices
	}
	if isSetStand(f) {
		p.Erased |= erasedSets
	}
	l.callees = map[*ssa.Function]int{}
	l.active, l.seen = map[*ssa.BasicBlock]bool{}, map[*ssa.BasicBlock]bool{}
	l.increment = map[*ssa.Phi]*ssa.BinOp{}
	l.locals = map[ssa.Value]string{}
	l.visits = map[ssa.Instruction][]*ssa.Parameter{}
	if writable {
		if err := l.checkReceiverWrites(); err != nil {
			return nil, err
		}
	}
	p.TypeArgs = l.typeArguments(sig)
	env := bindings{}
	fixed := g.fixed[f]
	if fixed != nil {
		l.fold = foldFunction(f, fixed, g.staticConstant)
	}
	for i, x := range f.Params {
		if l.ignored[x] {
			if g.skips.replaceable(f, i) {
				p.Inputs = append(p.Inputs, placeholder)
			}
			continue
		}
		if fixed != nil && fixed[i] != nil {
			env[x] = fixed[i]
			continue
		}
		if fn := g.functions[f][i]; fn != nil {
			if l.functions == nil {
				l.functions = map[ssa.Value]*ssa.Function{}
			}
			l.functions[x] = fn
			continue
		}
		if s := g.statics[x]; s != nil {
			for _, v := range s.from {
				l.readsConstants(v)
			}
			continue
		}
		if callback != nil && i == len(f.Params)-1 {
			break
		}
		t := l.argument(x.Type())
		if r := g.refs[x]; r != nil {
			t = "int"
			for _, v := range r.from {
				l.readsConstants(v)
			}
		}
		if code := g.codeParams[x]; code != nil {
			t = primitive(code)
		}
		if g.lentPart(x) {
			t = "string"
		}
		if snapshot != nil && i == 0 {
			if t = l.typ(snapshot); wrapped(x) != nil {
				t = l.wrap(snapshot)
			}
			if !writable {
				l.readOnly = x
			}
		} else if borrowReceiver && i == 0 {
			ptr, ok := x.Type().(*types.Pointer)
			if !ok || l.typ(ptr.Elem()) != "uint64" || !directAccesses(x, false, nil) {
				return nil, fmt.Errorf("%s: receiver escapes or aliases", f)
			}
			l.borrow, t = x, "uint64"
		} else if !borrowReceiver && !g.pointers && intPointer(x.Type()) && len(g.active) > 1 && l.borrow == nil && scalarAccesses(x) {
			if c := ambiguousScalarBorrow(f, x); c != nil {
				return nil, l.fail(c, "ambiguous scalar read and borrow")
			}
			l.borrow, t = x, "int"
		}
		if g.nils.value(x) {
			t = l.nilPair(t)
		}
		if t == "" {
			g.refused = g.refused || holdsPointer(x.Type(), map[types.Type]bool{})
			return nil, signatureFailure(f, x.Type(), errArgument)
		}
		if x == l.borrow {
			l.locals[x] = t
		}
		p.Inputs = append(p.Inputs, t)
		env[x] = &Expr{Op: "arg", Type: t, ID: len(p.Inputs) - 1}
		if g.rule && g.unknown != nil && len(g.active) == 1 {
			env[x] = l.trusted(env[x])
		}
		if g.lentPart(x) {
			l.lentText = env[x]
			env[x] = asBytes(env[x])
		}
	}
	if callback != nil {
		for _, x := range callback.captures {
			p.Inputs = append(p.Inputs, x.valueType())
		}
	}
	if literal != nil {
		for i, v := range f.FreeVars {
			t := literal.captures[i].valueType()
			l.locals[v] = t
			env[v] = &Expr{Op: "arg", Type: t, ID: len(p.Inputs)}
			p.Inputs = append(p.Inputs, t)
		}
	}
	for i := range sig.Results().Len() {
		if p.ReturnsReceiver {
			break // The final receiver follows.
		}
		v := sig.Results().At(i)
		t := l.argument(v.Type())
		if ref := l.refResult(); ref != nil && callback == nil && literal == nil && !borrowReceiver {
			t = "int"
			if g.refResults == nil {
				g.refResults = map[*Program]*staticRef{}
			}
			g.refResults[p] = ref
		}
		if len(g.active) > 1 && callback == nil && literal == nil && !borrowReceiver {
			if code := g.resultCode(f, i, 0); code != nil {
				t = primitive(code)
			}
		}
		if t == "" && callback == nil && literal == nil && !borrowReceiver && (snapshot == nil || sig.Recv() != nil) {
			t = l.newResult(i)
		}
		if t == "" {
			g.refused = g.refused || holdsPointer(v.Type(), map[types.Type]bool{})
			switch {
			case structPointer(v.Type()) != nil && !hasPointerReceiver(sig):
				return nil, l.resultError(v, "which may not point to a new struct")
			case returnsReceiverType(sig):
				return nil, l.resultError(v, "which may not be the receiver")
			}
			return nil, signatureFailure(f, v.Type(), errResult)
		}
		if g.nils.result(f, i) {
			t = l.nilPair(t)
		}
		p.Results = append(p.Results, t)
	}
	for range l.lentParameters() {
		p.Results = append(p.Results, "string")
	}
	if l.borrow != nil {
		if borrowReceiver && len(p.Results) == 0 {
			return nil, fmt.Errorf("%s: expected receiver method with a value result", f)
		}
		p.Results = append(p.Results, l.locals[l.borrow])
	}
	if p.WritableReceiver {
		p.Results = append(p.Results, p.Inputs[0])
	}
	if name := standsFor(f); name != "" {
		return l.sortBody(name)
	}
	// Effects determine whether to append a post-state. A void result alone
	// does not imply mutation, and a scalar return does not exclude it.
	direct := len(l.lentParameters()) == 0 && l.storesToSlice()
	if direct || len(p.Results) == 0 && sliceWindowInputs(p.Inputs) && p.Inputs[0] == "[]uint64" && l.callsSliceWriter(map[*ssa.Function]bool{}, 0) {
		if !sliceWindowInputs(p.Inputs) {
			return nil, fmt.Errorf("%s: writable function requires a leading integer slice argument followed by scalar arguments", f)
		}
		p.Writable = true
		p.Results = append(p.Results, p.Inputs[0])
		env[nil] = env[f.Params[0]] // Current memory version, distinct from the slice identity.
	}
	if len(g.active) == 1 && sig.Recv() == nil && callback == nil && literal == nil &&
		sig.TypeParams().Len() == 0 && scalarTypes(p.Inputs) && len(p.Results) == 1 && scalarTypes(p.Results) {
		for _, inst := range f.Blocks[0].Instrs {
			if it, ok := inst.(*ssa.Range); ok {
				if m, ok := it.X.(*ssa.MakeMap); ok {
					return l.stableRange(env, m, it)
				}
			}
		}
	}
	if err := l.findLoop(); err != nil {
		return nil, err
	}
	if p.Writable && g.pointers {
		return nil, refusal{fmt.Errorf("%s: store to a slice beside a pointer that may lead to it", f), errStore}
	}
	if p.Writable {
		if p.Inputs[0] != "[]uint64" && (l.header != nil || l.loops != nil) {
			return nil, fmt.Errorf("%s: unsupported typed slice writer loop", f)
		}
		if err := l.findScalarLocals(); err != nil {
			return nil, err
		}
		if l.header == nil && direct && len(f.Blocks) != 1 {
			return nil, fmt.Errorf("%s: direct slice stores require straight-line control or a loop", f)
		}
		if l.header != nil && l.loops == nil {
			p.Slots = append(p.Slots, "[]uint64")
		}
	}
	if l.borrow != nil && !borrowReceiver && (l.header != nil || l.loops != nil || p.Writable) {
		return nil, fmt.Errorf("%s: borrowed scalar requires acyclic read-only control", f)
	}
	if err := l.checkElementReads(); err != nil {
		return nil, err
	}
	if g.pointers {
		if err := l.findAddresses(); err != nil {
			return nil, err
		}
	} else if l.loops != nil && !l.p.Writable {
		// findLoop has done it, because loops keep these structs in slots.
	} else if err := l.findLocalStructs(false); err != nil {
		return nil, err
	}
	if err := l.checkShiftCounts(); err != nil {
		return nil, err
	}
	if err := l.checkElementOrder(); err != nil {
		return nil, err
	}
	if err := l.checkByteArrayOrder(); err != nil {
		return nil, err
	}
	l.initLocations()
	if callback == nil && !p.Writable && l.header == nil && l.loops == nil &&
		sig.Recv() == nil && sig.TypeParams().Len() == 0 && len(p.Results) == 1 && scalarTypes(p.Results) {
		if target := tailTarget(f); target != nil && (target == f || tailTarget(target) == f) {
			return l.tailLoop(target)
		}
	}
	if err := l.planJoins(); err != nil {
		return nil, err
	}
	var args bindings
	if l.loops != nil {
		args = maps.Clone(env)
	}
	var err error
	if g.heldMaps && g.rule && len(g.active) == 1 {
		p.Entry, err = l.enterRule(env)
	} else {
		p.Entry, err = l.walk(nil, f.Blocks[0], env, nil)
	}
	if err != nil {
		return nil, err
	}
	if p.WritableReceiver {
		p.encodeReceiverStores()
	}
	if l.loops != nil {
		p.Step, err = l.loopStep(args)
		if err != nil {
			return nil, err
		}
	} else if l.header != nil {
		if l.headerEnv == nil {
			return nil, fmt.Errorf("%s: unreachable loop", f)
		}
		p.Step, err = l.walk(nil, l.header, l.headerEnv, nil)
		if err != nil {
			return nil, err
		}
	}
	if l.fold != nil && len(l.seen) != len(l.fold.reachable) || l.fold == nil && !((l.variants != nil || l.nils != nil || l.graph.copied) && l.decided) && len(l.seen) != len(f.Blocks) {
		return nil, fmt.Errorf("%s: disconnected blocks", f)
	}
	if q := p.sharedCallee(); q != nil && p.Step == nil {
		p.InlinedLoop = q.Package + "." + q.Function
		if len(p.TypeArgs) == 0 {
			p.TypeArgs = slices.Clone(q.TypeArgs)
			p.locations.forwarded = true
		}
	}
	if err := l.checkMapVisits(); err != nil {
		return nil, err
	}
	p.numberSites()
	return p, nil
}

// Look through void wrappers before assigning loop slots. A read-only
// procedure may also take a leading slice. Preserve the existing recursive
// loop convention when a call leads back to the current function.
func (l *lowering) callsSliceWriter(writers map[*ssa.Function]bool, depth int) bool {
	if writes, ok := writers[l.f]; ok {
		return writes
	}
	if depth >= 32 {
		return false // Lowering diagnoses excessive call depth.
	}
	writers[l.f] = true // Recursive calls borrow the current window.
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			c, ok := inst.(*ssa.Call)
			if !ok || len(c.Call.Args) == 0 || !l.firstSlice(c.Call.Args[0]) {
				continue
			}
			f := c.Call.StaticCallee()
			if f == nil || f.Signature.Results().Len() != 0 {
				continue
			}
			f, args := l.instance(f)
			if f.Pkg == nil {
				continue
			}
			f.Pkg.Build()
			child := lowering{graph: l.graph, f: f, p: &Program{}}
			if child.specialize(f.Signature, args...) == nil && (child.storesToSlice() || child.callsSliceWriter(writers, depth+1)) {
				return true
			}
		}
	}
	writers[l.f] = false
	return false
}

func (l *lowering) storesToSlice() bool {
	if len(l.f.Params) == 0 {
		return false
	}
	for _, b := range l.f.Blocks {
		for _, inst := range b.Instrs {
			store, ok := inst.(*ssa.Store)
			if !ok {
				continue
			}
			if addr, ok := store.Addr.(*ssa.IndexAddr); ok && l.firstSlice(addr.X) {
				return true
			}
		}
	}
	return false
}

func intLiteral(v ssa.Value, n int64) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value != nil && c.Value.Kind() == constant.Int && constant.Compare(c.Value, token.EQL, constant.MakeInt64(n))
}

// Preserve the published byte and read-only scan layouts. All other
// scalar loops use the same live-value planner as multi-header control.
func (l *lowering) legacyLoop(h *ssa.BasicBlock) bool {
	if l.graph.rule || l.pointers || l.unknown != nil || slices.ContainsFunc(l.p.Inputs, isList) {
		return false
	}
	var slots []string
	for _, inst := range h.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		slots = append(slots, l.typ(phi.Type()))
	}
	if len(slots) == 0 {
		return false
	}
	// The legacy single-entry environment cannot select between paths.
	entries := 0
	for _, pred := range h.Preds {
		if !h.Dominates(pred) {
			entries++
			for b := pred; b != nil; b = b.Idom() {
				if len(b.Preds) > 1 {
					return false
				}
			}
		}
	}
	if entries != 1 {
		return false
	}
	// The compatibility path below puts int cursors before accumulators.
	if slices.Equal(slots, []string{"uint64", "int"}) {
		slices.Reverse(slots)
	}
	if l.p.byteLoopLayout(slots) {
		// Only a leaf root has the historical byte-loop contract. A
		// nested loop must not silently restart at the 256-visit bound.
		if len(l.graph.active) > 1 {
			return false
		}
		for _, b := range l.f.Blocks {
			for _, i := range b.Instrs {
				if c, ok := i.(*ssa.Call); ok && c.Call.StaticCallee() != nil {
					return false
				}
			}
		}
		return true
	}
	return l.p.searchLoopLayout(slots) || l.p.scanLoopLayout(slots)
}

func (l *lowering) findLoop() error {
	var headers []*ssa.BasicBlock
	for _, b := range l.f.Blocks {
		for _, s := range b.Succs {
			if s.Dominates(b) && !slices.Contains(headers, s) && (l.fold == nil || l.fold.reachable[s]) {
				headers = append(headers, s)
			}
		}
	}
	if len(headers) == 0 {
		return nil
	}
	// Keep all historical all-int sorting layouts intact.
	if l.p.Writable && len(headers) == 1 && !every(l.p.Inputs[1:], "int") {
		l.p.Version = wireVersion(explicitFuel)
	}
	if err := l.prepareLocalMaps(); err != nil {
		return err
	}
	if err := l.findLocalStructs(true); err != nil {
		return err
	}
	if l.p.Writable && len(headers) > 1 {
		return l.planWindowLoops(headers)
	}
	if l.structs != nil || l.projection != nil || l.keepsMap || len(headers) > 1 || !l.p.Writable && (l.callback != nil || l.hasByteArrays() || !l.legacyLoop(headers[0])) {
		return l.planLoops(headers)
	}
	h := headers[0]
	l.header = h
	pre := -1
	for i, b := range h.Preds {
		if !h.Dominates(b) {
			if pre != -1 {
				return l.fail(h.Instrs[0], "multiple preheaders")
			}
			pre = i
		}
	}
	if pre < 0 {
		return l.fail(h.Instrs[0], "missing preheader")
	}
	for _, inst := range h.Instrs {
		phi, ok := inst.(*ssa.Phi)
		if !ok {
			break
		}
		t := l.typ(phi.Type())
		if t == "" || fixedSigned(t) || (l.p.Writable && !l.p.genericLoop() && t != "int" && t != "bool") {
			return l.fail(phi, "unsupported loop slot")
		}
		l.phis = append(l.phis, phi)
		if l.typ(phi.Type()) != "int" || !intLiteral(phi.Edges[pre], -1) {
			continue
		}
		refs := phi.Referrers()
		if refs == nil || len(*refs) != 1 {
			continue
		}
		inc, ok := (*refs)[0].(*ssa.BinOp)
		if !ok || inc.Block() != h || inc.Op != token.ADD || inc.X != phi || !intLiteral(inc.Y, 1) {
			continue
		}
		for j, e := range phi.Edges {
			if j != pre && e != inc {
				return l.fail(phi, "inconsistent range increment")
			}
		}
		l.increment[phi] = inc
	}
	if len(l.phis) == 0 {
		return l.fail(h.Instrs[0], "missing loop slots")
	}
	// Index slots precede accumulators. Keep declaration order within a sort.
	slices.SortStableFunc(l.phis, func(x, y *ssa.Phi) int {
		a, b := l.typ(x.Type()) == "int", l.typ(y.Type()) == "int"
		if a == b {
			return 0
		}
		if a {
			return -1
		}
		return 1
	})
	for _, phi := range l.phis {
		l.p.Slots = append(l.p.Slots, l.typ(phi.Type()))
	}
	return nil
}

func (l *lowering) value(env bindings, v ssa.Value) *Expr {
	e := l.plainValue(env, v)
	if l.graph != nil && l.nils != nil && e != nil && l.p.isNilPair(e.Type) {
		return l.field(e, nilItems)
	}
	return e
}

// plainValue is value, but a slice or a map can have two parts, see nil_lists.go.
func (l *lowering) plainValue(env bindings, v ssa.Value) *Expr {
	if l.store != nil && l.reference(env, v) != nil {
		return nil
	}
	if l.locals[v] != "" || l.readOnly != nil && v == l.readOnly {
		return nil
	}
	if held, inner := l.innerHeld(env, v); inner && held != nil {
		return l.field(held, heldEntries)
	} else if inner {
		return nil
	}
	if a, address := v.(*ssa.IndexAddr); address && !l.kept[a] || l.refs[v] != nil {
		return nil // A position is not a value, because it does not name its table.
	}
	if v != nil && isError(v.Type()) && l.errorCode(v) != nil {
		return l.codeError(env[v], l.errorCode(v))
	}
	if e := l.locationValue(v); e != nil {
		return e
	}
	if l.pointers {
		if p := l.pointerTo(env, v); p != nil {
			return p
		}
	}
	if h := l.heldIn(v); h.stored && h.kept {
		return l.localLoad(env, heldBy(v)) // The same memory, with the stores so far.
	}
	if e := env[v]; e != nil {
		if e.Op == "asserted-pointer" || e.Op == "map-history" || e.Op == "box" || e.Op == "nil-interface" {
			return nil
		}
		return e
	}
	if addr := l.receiverRead(v); addr != nil {
		return l.localLoad(env, addr)
	}
	if e := l.fixedValue(v); e != nil {
		return e
	}
	if e := l.folded(v); v != nil && e != nil {
		return e
	}
	if f, ok := v.(*ssa.Function); ok && l.graph != nil && l.unknown != nil && (timeCall(f) == "Now" || environmentCall(f) != "") {
		return &Expr{Op: "const", Type: dependencyFlag, Value: "true"} // Its calls are unknown code.
	}
	if c, ok := v.(*ssa.Const); ok && c.Value == nil {
		typ := l.argument(c.Type())
		if typ == dependencyFlag {
			return &Expr{Op: "const", Type: dependencyFlag, Value: "false"}
		}
		if typ == errorFlag {
			return &Expr{Op: "const", Type: errorFlag, Value: "false"}
		}
		if carried(typ) {
			return zeroLiteral(typ) // The zero value of a type parameter.
		}
		if isMap(typ) || isSequence(typ) {
			return &Expr{Op: "const", Type: typ, Value: "[]"}
		}
		return l.zeroRecord(typ)
	}
	if c, ok := v.(*ssa.Const); ok {
		return constantOf(c.Value, l.typ(c.Type()))
	}
	return nil
}

func (l *lowering) constantByteIndex(env bindings, v *ssa.Index) *Expr {
	c, ok := v.X.(*ssa.Const)
	i := l.value(env, v.Index)
	if ok && i != nil && c.Value != nil && c.Value.Kind() == constant.String {
		// A long text is a table when the index always fits.
		s := constant.StringVal(c.Value)
		if most, known := l.unsignedBound(i); known && len(s) >= longText && len(s) <= maxTable && most < uint64(len(s)) {
			return tableCell([]byte(s), i)
		}
	}
	if !ok || c.Value == nil || c.Value.Kind() != constant.String || i == nil || i.Type != "uint8" {
		return nil
	}
	// The byte index ranges over [0,256), so this read never faults.
	s := constant.StringVal(c.Value)
	if len(s) < 256 {
		return nil
	}
	return &Expr{Op: "byte-table", Type: "uint8", Value: hex.EncodeToString([]byte(s[:256])), Args: []*Expr{i}}
}

func (l *lowering) next(from *ssa.BasicBlock, env bindings, checks []*Expr) (*Node, error) {
	j := slices.Index(l.header.Preds, from)
	if j < 0 {
		return nil, fmt.Errorf("%s: missing predecessor", l.f)
	}
	pre := !l.header.Dominates(from)
	if pre {
		if l.headerEnv != nil {
			return nil, fmt.Errorf("%s: multiple paths into loop", l.f)
		}
		l.headerEnv = maps.Clone(env)
	}
	n := &Node{Kind: "next", Checks: checks}
	l.p.locations.exits[n] = l.p.locations.loop
	for i, phi := range l.phis {
		e := l.value(env, phi.Edges[j])
		var key ssa.Value = phi
		if inc := l.increment[phi]; inc != nil {
			key = inc
			if pre {
				e = &Expr{Op: "const", Type: "int", Value: "0"}
			} else {
				e = &Expr{Op: "+", Type: "int", Args: []*Expr{e, {Op: "const", Type: "int", Value: "1"}}}
				l.p.locations.checks[e] = l.site(inc)
				n.Checks = append(n.Checks, e)
			}
		}
		if pre {
			l.headerEnv[key] = &Expr{Op: "slot", Type: l.p.Slots[i], ID: i}
		}
		if e == nil {
			return nil, l.fail(phi, "unresolved incoming value")
		}
		n.Values = append(n.Values, e)
	}
	if l.p.Writable {
		for i, local := range l.carried {
			if env[local] == nil {
				return nil, l.fail(local.(ssa.Instruction), "loop slot has no incoming state")
			}
			n.Values = append(n.Values, env[local])
			if pre {
				l.headerEnv[local] = &Expr{Op: "slot", Type: l.p.Slots[len(l.phis)+i], ID: len(l.phis) + i}
			}
		}
		if pre {
			l.headerEnv[nil] = &Expr{Op: "slot", Type: "[]uint64", ID: len(l.phis) + len(l.carried)}
		}
		n.Values = append(n.Values, env[nil])
	}
	return n, nil
}

// Direct calls and statically resolved callbacks share code identity and
// result projection. The specialized higher-order helper itself must not
// be cached by declaration alone: its bound code can vary at every site.
func (l *lowering) bindCallee(target callable, borrow, invoke bool, callback, literal *callable) (int, error) {
	if id, ok := l.callees[target.instance]; ok && callback == nil {
		return id, nil
	}
	p, err := l.lowerBound(target.fn, borrow, callback, literal, target.typeArgs...)
	if err != nil {
		return 0, err
	}
	if invoke && p.ReadOnlyReceiver {
		// Only a snapshot of a non-escaping local crosses this boundary.
		if len(p.Callees) != 0 {
			return 0, fmt.Errorf("expected a leaf pointer method")
		}
		if err := Validate(p); err != nil {
			return 0, err
		}
		p.ReadOnlyReceiver = false
	}
	id := len(l.p.Callees)
	if callback == nil {
		l.callees[target.instance] = id
	}
	l.p.Callees = append(l.p.Callees, p)
	return id, nil
}

func (l *lowering) finishCall(e *Expr, id int) {
	e.Op, e.ID = "call", id
	if l.unknown != nil || l.p.Records[e.Type].Pointer {
		// Two equal calls can return different things, and a test of one returned
		// pointer says nothing about the other. numberSites makes it final.
		e.Site = l.nextCall()
	}
	if len(l.p.callee(id).Results) != 1 {
		e.Type = "tuple"
	}
}

func (l *lowering) call(env bindings, c *ssa.Call) (*Expr, error) {
	if e, handled, err := l.callableCall(env, c); handled {
		return e, err
	}
	e := &Expr{Type: l.argument(c.Type())}
	var borrowed frameSlot
	for i, a := range c.Call.Args {
		if i != 0 && i == len(c.Call.Args)-1 && l.skips.ignoresLast(c, map[*ssa.Function]bool{l.f: true}) {
			break
		}
		if l.ignoredArgument(c, i) {
			e.Args = append(e.Args, placeholderValue())
			continue
		}
		if l.knownFunction(a) != nil || l.staticArgument(a) != nil {
			e.Args = append(e.Args, nil) // specializedCall removes it.
			continue
		}
		if ref, at := l.refArgument(env, a); ref != nil && at != nil {
			e.Args = append(e.Args, at)
			continue
		}
		x := l.value(env, a)
		if code := l.errorCode(a); code != nil {
			x = l.codeValue(env, a, code)
		}
		if a == l.readOnly {
			x = env[a]
		} else if l.locals[a] != "" {
			if borrowed.key != nil {
				return nil, l.fail(c, "multiple borrowed addresses")
			}
			borrowed = liveCell(a, l.locals[a])
			x = borrowed.load(env)
		}
		if x == nil {
			x = l.newMap(env, a)
		}
		if x == nil {
			return nil, l.unresolvedArgument(c)
		}
		e.Args = append(e.Args, x)
	}
	if b, ok := c.Call.Value.(*ssa.Builtin); ok {
		switch b.Name() {
		case "min", "max":
			// SSA evaluates the arguments before the builtin. Fold the
			// resulting values into the IR's binary min and max operations.
			if len(e.Args) == 0 || !number(e.Type) && !float(e.Type) {
				return nil, l.fail(c, "expected number min/max arguments")
			}
			acc := e.Args[0]
			for _, arg := range e.Args[1:] {
				op := b.Name()
				if float(e.Type) {
					op = "float-" + op
				}
				acc = &Expr{Op: op, Type: e.Type, Args: []*Expr{acc, arg}}
			}
			return acc, nil
		case "len":
			e.Op = b.Name()
			return e, nil
		}
		return nil, l.fail(c, "unsupported builtin")
	}
	f := c.Call.StaticCallee()
	if c.Call.IsInvoke() {
		method, x, err := l.dispatch(env, c)
		if err != nil {
			return nil, err
		}
		f = method
		e.Args = append([]*Expr{x}, e.Args...)
	}
	if f == nil {
		f = l.functions[c.Call.Value]
	}
	if f == nil {
		return nil, l.fail(c, "indirect call")
	}
	target := l.target(f)
	f = target.fn
	if l.nils != nil && len(f.Params) == len(e.Args) && len(e.Args) == len(c.Call.Args) {
		for i, x := range e.Args {
			if x == nil || !l.nils.value(f.Params[i]) {
				continue
			}
			if e.Args[i] = l.withNil(env, c.Call.Args[i], x, l.nilPair(x.Type)); e.Args[i] == nil {
				return nil, l.fail(c, nilUnknown)
			}
		}
	}
	if err := l.checkCarry(env, f, c); err != nil {
		return nil, err
	}
	borrowReceiver := false
	local := l.callsStruct(c)
	if f.Signature.Recv() != nil && !l.pointers && !c.Call.IsInvoke() && !l.onReceiver(c) && local == nil && l.staticArgument(c.Call.Args[0]) == nil {
		_, borrowReceiver = types.Unalias(f.Signature.Recv().Type()).(*types.Pointer)
	}
	if borrowReceiver {
		if len(c.Call.Args) == 0 || borrowed.key != c.Call.Args[0] || borrowed.typ != "uint64" || f.Signature.Results().Len() != 1 {
			return nil, l.fail(c, "expected a direct method on a non-escaping scalar local")
		}
	}
	id := selfCallee
	if f == l.f {
		if !l.sameInstance(target.typeArgs) {
			return nil, l.fail(c, "recursive call changes type arguments")
		}
		if !sliceTransformer(l.p) || l.header == nil {
			if problem := l.recursionProblem(); problem != "" {
				return nil, l.fail(c, problem)
			}
			if slices.Contains(e.Args, nil) {
				return nil, l.fail(c, "recursive call with a function or a fixed table as argument")
			}
		}
		l.p.Recursive = true
	} else {
		var err error
		var handled bool
		if (f.Signature.Recv() == nil || !c.Call.IsInvoke() && l.staticArgument(c.Call.Args[0]) != nil) && len(target.typeArgs) == 0 {
			var rest []*Expr
			if id, rest, handled, err = l.fixedCall(f, c, e.Args); handled {
				e.Args = rest
			}
		}
		if !handled && slices.Contains(e.Args, nil) {
			return nil, l.unresolvedArgument(c)
		}
		if !handled && l.graph.borrows(f) && !l.pointers && local == nil && !l.onReceiver(c) && !l.ignoredArgument(c, 0) {
			return nil, l.fail(c, "function called with a pointer to a struct that the caller does not own")
		}
		if !handled {
			id, err = l.bindCallee(target, borrowReceiver, c.Call.IsInvoke(), nil, nil)
		}
		if err != nil {
			if l.readOnly != nil {
				return nil, l.readOnlyCallError(c, f, err)
			}
			return nil, fmt.Errorf("%w: %w", l.fail(c, "unsupported callee"), err)
		}
	}
	l.finishCall(e, id)
	callee := l.p.callee(id)
	if l.nils.result(f, 0) && len(callee.Results) == 1 {
		e.Type = l.nilPair(e.Type)
	}
	if err := l.visitCall(c, callee); err != nil {
		return nil, err
	}
	for _, a := range c.Call.Args {
		if m, ok := a.(*ssa.MakeMap); ok && slices.ContainsFunc(callee.Results, callee.returnsMap) && !settled(m, c) {
			return nil, l.fail(c, changesHeldMap).because(errMapChanged)
		}
	}
	if c.Call.IsInvoke() && (callee.Writable || callee.WritableReceiver || len(callee.Results) == 0) {
		return nil, l.fail(c, "interface method must be read-only")
	}
	if ref := l.refResults[callee]; ref != nil {
		if l.refs == nil {
			l.refs = map[ssa.Value]*staticRef{}
		}
		l.refs[c], e.Type = ref, "int"
	}
	if code := l.errorCode(c); code != nil && e.Type != "tuple" {
		e.Type = primitive(code)
	}
	if err := l.newStructCall(c, e, callee); err != nil {
		return nil, err
	}
	results := callee.Results
	if local != nil && callee.Step != nil && !l.p.readableValue(callee.Inputs[0]) {
		return nil, l.fail(c, "method with a loop called on a local struct with an array").because(errBorrow)
	}
	if callee.WritableReceiver {
		root := local
		if local == nil {
			if !l.p.WritableReceiver || !l.onReceiver(c) {
				return nil, l.fail(c, "writing method called on another struct")
			}
			// No slice can share an array in a local struct, because the
			// address of the array never leaves the function.
			if l.p.sharesStores(callee) {
				return nil, l.fail(c, "call stores an array that a slice may share")
			}
			root = l.f.Params[0]
		}
		last := len(results) - 1
		if last == 0 {
			e.Type = results[0]
		}
		env[root] = callResult(e, results[last], last)
		if last == 1 {
			env[c] = callResult(e, results[0], 0)
		}
	}
	if borrowed.key != nil {
		if len(results) == 1 {
			e.Type = results[0]
		}
		if len(results) == 0 || results[len(results)-1] != borrowed.typ || !borrowed.write(env, callResult(e, borrowed.typ, len(results)-1)) {
			return nil, l.fail(c, "invalid borrowed cell result")
		}
		if n := f.Signature.Results().Len(); n == 1 {
			env[c] = callResult(e, l.typ(c.Type()), 0)
		}
	}
	if callee.Writable {
		if len(c.Call.Args) == 0 || !l.firstSlice(c.Call.Args[0]) {
			return nil, l.fail(c, "writable callee must borrow the caller's first parameter")
		}
		if !l.p.Writable {
			return nil, l.fail(c, "writable callee must borrow the caller's exclusive slice")
		}
		if len(results) == 1 {
			e.Type = "[]uint64"
		} else if f.Signature.Results().Len() == 1 {
			env[c] = callResult(e, results[0], 0)
		}
	}
	if l.p.Writable && len(callee.Inputs) > 0 && callee.Inputs[0] == "[]uint64" {
		if !l.firstSlice(c.Call.Args[0]) {
			return nil, l.fail(c, "slice callee must use the caller's first parameter")
		}
		e.Args[0] = env[nil]
		if callee.Writable {
			env[nil] = callResult(e, "[]uint64", len(results)-1)
		}
	}
	return e, nil
}

// A representation-preserving type change on a slice (for example S to []E)
// retains the same borrowed backing storage.
func (l *lowering) firstSlice(v ssa.Value) bool {
	for {
		change, ok := v.(*ssa.ChangeType)
		if !ok || !isSlice(l.typ(change.Type())) || l.typ(change.X.Type()) != l.typ(change.Type()) {
			break
		}
		v = change.X
	}
	return len(l.f.Params) != 0 && v == l.f.Params[0]
}

func (l *lowering) walk(from, b *ssa.BasicBlock, env bindings, checks []*Expr) (*Node, error) {
	return l.walkSegment(from, b, env, checks, nil)
}

func (l *lowering) walkSegment(from, b *ssa.BasicBlock, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	var phase *loopPhase
	if l.loops != nil {
		phase = l.loops.at(b)
		if phase != nil && from != nil {
			return l.loopNext(from, phase, env, checks, stores)
		}
	}
	if b == l.header && from != nil {
		return l.next(from, env, checks)
	}
	if j := l.joins[b]; j != nil {
		return l.jump(from, b, j, env, checks)
	}
	if !l.work.charge(len(b.Instrs), maxIRSize) || len(l.active) > 512 || l.active[b] {
		return nil, l.fail(b.Instrs[0], "cycle or excessive path expansion").because(errLimit)
	}
	l.active[b], l.seen[b] = true, true
	defer delete(l.active, b)
	start := 0
	if phase != nil {
		start = len(phase.phis)
	} else if b == l.header {
		start = len(l.phis)
	} else if from != nil {
		var err error
		start, err = l.bindPhis(from, b, env)
		if err != nil {
			return nil, err
		}
	}
	return l.walkTail(b, start, env, checks, stores)
}

func (l *lowering) walkTail(b *ssa.BasicBlock, start int, env bindings, checks []*Expr, stores []ReceiverStore) (*Node, error) {
	// Keep checks in SSA order even when an arithmetic result is discarded.
	recordArithmetic := func(inst ssa.Instruction, e *Expr) {
		kind := operationCheck(e)
		if e.Type == "int" || kind == checkShift {
			l.renderSite(e, inst.Pos())
		}
		if kind != noCheck {
			if l.beforeCheck != nil {
				l.beforeCheck[e] = l.projectRoots(env)
			}
			l.p.locations.checks[e] = l.site(inst)
			checks = append(checks, e)
		}
	}
	for j := start; j < len(b.Instrs); j++ {
		inst := b.Instrs[j]
		if err := l.checkNilUse(env, inst); err != nil {
			return nil, err
		}
		if l.initializers[inst] {
			if err := l.storeSame(env, inst, &stores); err != nil {
				return nil, err
			}
			continue
		}
		if l.unknown != nil {
			if n, handled, err := l.unknownCall(b, j, env, &checks, stores); n != nil || err != nil {
				return n, err
			} else if handled {
				continue
			}
		}
		if v, ok := inst.(ssa.Value); ok && l.ignored[v] {
			continue
		}
		if v, ok := inst.(*ssa.Store); ok && l.ignored[v.Addr] {
			continue // Only an ignored function reads this variable.
		}
		if l.heldMaps {
			if n, handled, err := l.heldMapStep(b, j, env, checks, &stores); n != nil || err != nil {
				return n, err
			} else if handled {
				continue
			}
		}
		if l.nils != nil {
			if n, handled, err := l.nilStep(b, j, env, checks, stores); n != nil || err != nil {
				return n, err
			} else if handled {
				continue
			}
		}
		if n, handled, err := l.errorStep(b, j, env, &checks, stores); n != nil || err != nil {
			return n, err
		} else if handled {
			continue
		}
		if skip, err := l.errorPart(env, inst); err != nil {
			return nil, err
		} else if skip {
			continue
		}
		if l.pointers {
			if n, handled, err := l.pointerStep(b, j, env, checks, stores); n != nil || err != nil {
				return n, err
			} else if handled {
				continue
			}
		}
		if skip, err := l.errorfPart(env, inst); err != nil {
			return nil, err
		} else if skip {
			continue
		}
		if done, err := l.formattedText(env, inst); err != nil {
			return nil, err
		} else if done {
			continue
		}
		if l.computedStep(inst) {
			continue
		}
		if more, handled, err := l.byteArrayStep(env, inst); err != nil {
			return nil, err
		} else if checks = append(checks, more...); handled {
			continue
		}
		// This comes before buildSlice, which would take the make on its own.
		if check, handled := l.copiesString(env, inst); handled {
			if check != nil {
				l.p.locations.checks[check] = l.site(inst)
				checks = append(checks, check)
			}
			continue
		}
		if e, handled, err := l.buildSlice(env, inst); err != nil {
			return nil, err
		} else if handled {
			if e != nil {
				env[inst.(ssa.Value)] = e
				if requiresCheck(e) {
					l.p.locations.checks[e] = l.site(inst)
					checks = append(checks, e)
				}
			}
			continue
		}
		if l.store != nil {
			n, handled, err := l.memoryAccess(env, inst, &stores)
			if n != nil || err != nil {
				if n != nil {
					n.Checks, n.ReceiverStores = checks, stores
				}
				return n, err
			}
			if handled {
				continue
			}
		}
		if v, ok := inst.(ssa.Value); ok {
			if e := l.folded(v); e != nil {
				env[v] = e
				continue
			}
		}
		if c, ok := inst.(*ssa.Call); ok {
			if e := l.digestCall(env, c); e != nil {
				env[c] = e
				continue
			}
			e := l.searchCall(env, c)
			if e == nil {
				e = l.zoneCall(env, c)
			}
			if e != nil {
				env[c] = e
				continue
			}
			if e := l.numberOfBool(env, c); e != nil {
				env[c] = e
				continue
			}
		}
		if handled, err := l.listMap(env, inst); err != nil {
			return nil, err
		} else if handled {
			continue
		}
		if writesMap(inst) != "" {
			return l.localMap(b, j, env, checks, stores)
		}
		if handled, check, err := l.variableRead(env, inst); err != nil {
			return nil, err
		} else if handled {
			if check != nil {
				l.p.locations.checks[check] = l.site(inst)
				checks = append(checks, check)
			}
			continue
		}
		if handled, err := l.captureStorage(env, inst); err != nil {
			return nil, err
		} else if handled {
			continue
		}
		if handled, err := l.scalarStorage(env, inst); err != nil {
			return nil, err
		} else if handled {
			continue
		}
		if access, handled, err := l.indexedAccess(env, inst, &stores); err != nil {
			return nil, err
		} else if handled {
			for _, check := range access {
				l.p.locations.checks[check] = l.site(inst)
				checks = append(checks, check)
			}
			continue
		}
		if l.variants != nil {
			if n, handled, err := l.variantStep(b, j, env, checks, stores); n != nil || err != nil {
				return n, err
			} else if handled {
				continue
			}
		}
		switch v := inst.(type) {
		case *ssa.MakeMap, *ssa.Lookup, *ssa.MapUpdate:
			if look, ok := inst.(*ssa.Lookup); ok && l.mapInput(env, look) {
				continue
			}
			return l.localMap(b, j, env, checks, stores)
		case *ssa.Range:
			if l.typ(v.X.Type()) == "string" {
				env[v] = &Expr{Op: "const", Type: "int", Value: "0"}
				continue
			}
			if m := l.value(env, v.X); m != nil && isMap(m.Type) {
				if err := l.visit(v, v.X); err != nil {
					return nil, err
				}
				env[v] = &Expr{Op: "const", Type: "int", Value: "0"}
				continue
			}
			if _, ok := v.X.Type().Underlying().(*types.Map); ok {
				return nil, l.fail(v, rangeOther).because(errMapRange)
			}
		case *ssa.Next:
			it, ok := v.Iter.(*ssa.Range)
			if ok && !v.IsString && env[it] != nil {
				if m := l.value(env, it.X); m != nil && isMap(m.Type) {
					l.nextEntry(env, v, m)
					continue
				}
			}
			if !ok || !v.IsString || env[it] == nil {
				break
			}
			str := l.value(env, it.X)
			if str == nil {
				break
			}
			// The iterator carries a byte offset. Preserve its old value for
			// both the key and the rune before advancing to the next scalar.
			advance := &Expr{Op: "next-offset", Type: "int", Args: []*Expr{str, env[it]}}
			env[v], env[it] = advance, advance
			continue
		case *ssa.TypeAssert:
			if err := l.assertConcrete(env, v); err != nil {
				return nil, err
			}
			continue
		case *ssa.Extract:
			if _, ok := v.Tuple.(*ssa.TypeAssert); ok && env[v] != nil {
				continue
			}
			if _, ok := v.Tuple.(*ssa.Lookup); ok && env[v] != nil {
				continue
			}
			if next, ok := v.Tuple.(*ssa.Next); ok && !next.IsString && env[v] != nil {
				continue
			}
			tuple := env[v.Tuple]
			if tuple != nil && tuple.Op == "next-offset" {
				str, index := tuple.Args[0], tuple.Args[1]
				switch v.Index {
				case 0:
					length := &Expr{Op: "len", Type: "int", Args: []*Expr{str}}
					env[v] = &Expr{Op: "<", Type: "bool", Args: []*Expr{index, length}}
				case 1:
					env[v] = index
				case 2:
					env[v] = &Expr{Op: "decode-rune", Type: "int32", Args: []*Expr{str, index}}
				}
				continue
			}
			if tuple == nil || tuple.Op != "call" || tuple.Type != "tuple" {
				break
			}
			env[v] = &Expr{Op: "extract", Type: l.argument(v.Type()), ID: v.Index, Args: []*Expr{tuple}}
			if code := l.errorCode(v); code != nil {
				env[v].Type = primitive(code)
			}
			if c, ok := v.Tuple.(*ssa.Call); ok && l.nils.result(bodyOf(c.Call.StaticCallee()), v.Index) {
				env[v].Type = l.nilPair(env[v].Type)
			}
			if id := l.structs[v]; id != 0 {
				env[v].Type = l.p.callee(tuple.ID).Results[v.Index]
				stores = append(stores, ReceiverStore{Local: id, Value: env[v]})
			}
			continue
		case *ssa.Store:
			if handled, err := l.outsideStore(env, v); err != nil {
				return nil, err
			} else if handled {
				continue
			}
			if err := l.recordStore(env, v, &stores); err != nil {
				return nil, err
			}
			continue
		case *ssa.Alloc, *ssa.FieldAddr, *ssa.Field:
			if l.p.Writable {
				return nil, l.fail(inst, "local storage in writable function")
			}
			if l.localRecord(env, inst) {
				if id := l.structs[inst.(ssa.Value)]; id != 0 {
					stores = append(stores, ReceiverStore{Local: id, Value: env[inst.(ssa.Value)]})
				}
				continue
			}
			return nil, l.localStorage(inst)
		case *ssa.BinOp:
			// Normalized range increments are already bound to slots.
			if env[v] != nil {
				continue
			}
			if _, slice := v.X.Type().Underlying().(*types.Slice); slice {
				return nil, l.fail(v, nilSlice).because(errNilSlice)
			}
			if len(l.f.Params) != 0 && nilTest(v, l.f.Params[0]) && (l.readOnly == l.f.Params[0] || l.p.WritableReceiver) {
				env[v] = boolLiteral(v.Op == token.NEQ)
				continue
			}
			if _, isMap := v.X.Type().Underlying().(*types.Map); isMap && !l.localMapTest(env, v) && !l.fixed(v) {
				return nil, l.fail(v, nilMap).because(errNilMap)
			}
			if l.localMapTest(env, v) || l.interfaceTest(env, v) {
				continue
			}
			if stringConcat(v) && l.messageInput(env, v.X) && l.messageInput(env, v.Y) && l.messageOnly(v) {
				l.p.Erased |= erasedConcat
				continue
			}
			if e := l.refTest(env, v); e != nil {
				env[v] = e
				continue
			}
			if e := l.codeTest(env, v); e != nil {
				env[v] = e
				continue
			}
			if isError(v.X.Type()) && isError(v.Y.Type()) && !nilConstant(v.X) && !nilConstant(v.Y) {
				return nil, l.fail(v, "comparison of two errors")
			}
			if l.refs[v.X] != nil || l.refs[v.Y] != nil {
				// The same position in two tables is not the same address.
				return nil, l.fail(v, "comparison of a pointer into a package table with another pointer")
			}
			if problem := l.floatProblem(v); problem != "" {
				return nil, l.fail(v, problem)
			}
			e := l.binary(v, l.operands(env))
			if e == nil {
				break
			}
			if e.Type == "string" && v.Op == token.ADD {
				e.Op = "concat"
			}
			env[v] = e
			recordArithmetic(v, e)
			continue
		case *ssa.UnOp:
			if v.Op == token.MUL {
				if z := l.zoneRead(v); z != nil {
					env[v] = z
					continue
				}
				if z := l.locationValue(v); z != nil {
					env[v] = z
					continue
				}
			}
			if v.Op == token.MUL && l.localRecord(env, v) {
				continue
			}
			if e := unary(v, l.operands(env)); e != nil {
				env[v] = e
				if operationCheck(e) != noCheck {
					recordArithmetic(v, e)
				}
				continue
			}
		case *ssa.ChangeType:
			x := l.value(env, v.X)
			dest := l.argument(v.Type())
			if x == nil || dest == "" {
				break
			}
			if dest == x.Type && (!isSequence(dest) || !l.p.Writable || l.firstSlice(v.X)) {
				env[v] = x
				continue
			}
			if r, ok := l.p.Records[dest]; ok && !r.Linked && slices.Equal(r.Fields, l.p.Records[x.Type].Fields) && slices.Equal(r.Skipped, l.p.Records[x.Type].Skipped) {
				args := make([]*Expr, len(r.Fields))
				for i := range args {
					args[i] = l.field(x, i)
				}
				env[v] = &Expr{Op: "struct", Type: dest, Args: args}
				continue
			}
		case *ssa.Slice:
			base := l.value(env, v.X)
			if base == nil || base.Type != "string" && (!isSequence(base.Type) || l.p.Writable || l.p.hasMemory()) || v.Max != nil {
				break
			}
			lo, hi := intBound(l.value(env, v.Low), l.p.Bits), intBound(l.value(env, v.High), l.p.Bits)
			if v.Low == nil {
				lo = &Expr{Op: "const", Type: "int", Value: "0"}
			}
			if v.High == nil {
				hi = &Expr{Op: "len", Type: "int", Args: []*Expr{base}}
			}
			if lo == nil || hi == nil {
				return nil, l.fail(v, "expected slice bounds no wider than an int")
			}
			e := &Expr{Op: "substring", Type: base.Type, Args: []*Expr{base, lo, hi}}
			env[v] = e
			l.p.locations.checks[e] = l.site(v)
			checks = append(checks, e)
			continue
		case *ssa.Index:
			if e := l.constantByteIndex(env, v); e != nil {
				env[v] = e
				continue
			}
			if e := indexedRead(l.value(env, v.X), intIndex(l.value(env, v.Index), l.p.Bits)); e != nil {
				env[v] = e
				l.p.locations.checks[e] = l.site(v)
				checks = append(checks, e)
				continue
			}
		case *ssa.Convert:
			x, t := l.value(env, v.X), l.typ(v.Type())
			if x == nil || t == "" {
				break
			}
			if x.Type == "string" && l.readsBytes(v) {
				env[v] = x
				continue
			}
			if x.Type == "string" && t == "[]uint8" || x.Type == "[]uint8" && t == "string" {
				env[v] = &Expr{Op: "byte-copy", Type: t, Args: []*Expr{x}}
				continue
			}
			if convertsToFloat(x.Type, t, l.p.Bits) {
				env[v] = &Expr{Op: "convert", Type: t, Args: []*Expr{x}}
				continue
			}
			if truncates(x.Type, t, l.p.Bits) {
				e := &Expr{Op: "truncate", Type: t, Args: []*Expr{x}}
				env[v] = e
				l.p.locations.checks[e] = l.site(v)
				checks = append(checks, e)
				continue
			}
			if x.Type == t && float(t) {
				env[v] = x
				continue
			}
			if !integerConversion(x.Type, t, l.p.Bits) {
				return nil, l.fail(v, "unsupported conversion")
			}
			if x.Type == t && signedWidth(t, l.p.Bits) != 0 {
				env[v] = x
			} else {
				env[v] = &Expr{Op: "convert", Type: t, Args: []*Expr{x}}
				if t == "int" || x.Type == "int" {
					l.renderSite(env[v], v.Pos())
				}
			}
			continue
		case *ssa.Call:
			if e := l.floatCall(env, v); e != nil {
				env[v] = e
				continue
			}
			if x, ok := v.Call.Value.(*ssa.Extract); ok && l.factoryCode[x] != nil {
				return l.applyFactoryClosure(env, v, l.factoryCode[x], checks, stores, j)
			}
			if l.tailRoot != nil && v.Call.StaticCallee() != nil {
				return l.tailNext(v, env, checks)
			}
			// Error construction has no residual call, so a loop body may build
			// one on an exit path without a scalar helper.
			if (l.p.genericLoop() || writesLog(v.Call.StaticCallee())) && l.eraseErrorCall(env, v) {
				continue
			}
			if l.p.pointerCalls() {
				if f := pointerMethod(v, l.f.Params[0].Type()); f != nil {
					e, err := l.pointerCall(env, v, f, &stores)
					if err != nil {
						return nil, err
					}
					if env[v] == nil {
						env[v] = e
					}
					checks = append(checks, e)
					continue
				}
			}
			if _, builtin := v.Call.Value.(*ssa.Builtin); !builtin && (l.p.genericLoop() || l.p.hasMemory()) && !l.onReceiver(v) && l.callsStruct(v) == nil && !l.makesStruct(v) {
				e, fault, err := l.composedCheck(env, v)
				if err != nil {
					return nil, err
				}
				checks = append(checks, e)
				if fault {
					n := &Node{Kind: "propagate", Checks: checks, Values: l.projectRoots(env)}
					l.p.locations.exits[n] = l.site(v)
					return n, nil
				}
				env[v] = e
				continue
			}
			if l.eraseErrorCall(env, v) {
				continue
			}
			if l.p.WritableReceiver && !pureBuiltin(v) && v.Call.StaticCallee() == nil {
				return nil, l.fail(v, "dynamic call in a writing method")
			}
			if builtin, ok := v.Call.Value.(*ssa.Builtin); ok && (builtin.Name() == "delete" || builtin.Name() == "clear") {
				return l.localMap(b, j, env, checks, stores)
			}
			if v.Call.IsInvoke() {
				if b, ok := l.interfaceValue(env, v.Call.Value); ok && b.dynamic == nil && !l.p.Writable && !l.p.hasMemory() {
					n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
					l.p.locations.exits[n] = l.site(v)
					return n, nil
				}
			}
			if l.closedInterfaceCall(env, v) {
				return l.interfaceCall(env, v, b, j, checks)
			}
			delete(env, v) // A loop can keep the result of the call in an earlier pass.
			e, err := l.call(env, v)
			if err != nil {
				return nil, err
			}
			if env[v] == nil {
				env[v] = e
			}
			if id := l.structs[v]; id != 0 {
				stores = append(stores, ReceiverStore{Local: id, Value: env[v]})
			}
			if local := l.callsStruct(v); local != nil {
				stores = append(stores, ReceiverStore{Local: l.structs[local], Value: env[local], Call: true})
			} else if e.Op == "call" && l.p.callee(e.ID).WritableReceiver {
				stores = append(stores, ReceiverStore{Value: env[l.f.Params[0]], Call: true})
			}
			// Unary min/max return their evaluated argument. It may be a
			// prior call, whose check and source location are already recorded.
			if _, builtin := v.Call.Value.(*ssa.Builtin); e.Op == "call" && !builtin {
				l.renderSite(e, v.Pos())
				l.p.locations.checks[e] = l.site(v)
				checks = append(checks, e)
			}
			continue
		case *ssa.Panic:
			// The model records only that Go panics, not the value.
			n := &Node{Kind: "panic", Checks: checks, ReceiverStores: stores}
			l.p.locations.exits[n] = l.site(v)
			return n, nil
		case *ssa.ChangeInterface:
			if !panicOnly(v) || l.value(env, v.X) == nil {
				break
			}
			continue
		case *ssa.MakeInterface:
			if panicOnly(v) && !l.p.WritableReceiver {
				if _, ok := v.X.(*ssa.Const); ok || l.messageInput(env, v.X) {
					continue
				}
			}
			if isError(v.Type()) {
				if err := l.boxError(env, v); err != nil {
					return nil, err
				}
				continue
			}
			if l.p.WritableReceiver {
				return nil, l.fail(v, "interface boxing in writable receiver methods is unsupported")
			}
			if err := l.box(env, v); err != nil {
				return nil, err
			}
			continue
		case *ssa.If:
			if l.ignored[v.Cond] {
				at, _ := emptyBranch(v, l.ignored)
				return l.walkSegment(b, at, env, checks, stores)
			}
			cond := l.value(env, v.Cond)
			if cond == nil {
				break
			}
			if (l.store != nil || l.fold != nil || l.variants != nil || l.nils != nil) && cond.Op == "const" {
				l.decided = true
				i := 0
				if cond.Value == "false" {
					i = 1
				}
				return l.walkSegment(b, b.Succs[i], env, checks, stores)
			}
			if yes, ok := l.taken(cond); ok {
				l.decided = true
				i := 0
				if !yes {
					i = 1
				}
				return l.walkSegment(b, b.Succs[i], env, checks, stores)
			}
			if there, ok := l.presence(env, v.Cond); ok {
				l.decided = true
				i := 0
				if !there {
					i = 1
				}
				return l.walkSegment(b, b.Succs[i], env, checks, stores)
			}
			return walkBranch(&Node{Checks: checks, ReceiverStores: stores}, cond, env, maps.Clone[bindings], func(path bindings, edge int) (*Node, error) {
				facts := l.facts
				defer func() { l.facts = facts }()
				l.facts = learn(facts, cond, edge == 0)
				if l.pointers {
					l.facts = learnPointer(l.facts, cond, edge == 0)
				}
				if l.nils != nil {
					l.facts = learnItems(l.facts, cond, edge == 0)
				}
				if l.repeats() {
					l.facts = append(slices.Clip(l.facts), errorFact{cond, edge == 0})
				}
				return l.walk(b, b.Succs[edge], path, nil)
			})
		case *ssa.Jump:
			return l.walkSegment(b, b.Succs[0], env, checks, stores)
		case *ssa.Return:
			if l.resume != nil {
				if len(v.Results) != 1 || len(stores) != 0 {
					return nil, l.fail(v, "expected a single frame result")
				}
				result := l.frameOperand(env, v.Results[0])
				if result == nil {
					return nil, l.fail(v, "unresolved frame result")
				}
				return l.resume(env, frameResult{value: result, checks: checks}, l.frameDepth)
			}
			n := &Node{Kind: "return", Checks: checks, ReceiverStores: stores}
			l.p.locations.exits[n] = l.site(v)
			if err := l.checkNilReturn(env, v); err != nil {
				return nil, err
			}
			for i, r := range v.Results {
				if l.p.ReturnsReceiver {
					break
				}
				e := l.value(env, r)
				if l.refResults[l.p] != nil {
					e = l.returnedRef(env, r)
				}
				if _, null := r.(*ssa.Const); null && slices.Contains(l.p.NilResults, i) {
					e = l.zeroRecord(l.p.Results[i])
				}
				if code := l.errorCode(r); i < len(l.p.Results) && l.p.Results[i] != errorFlag && l.p.Results[i] != errorRecord && isError(r.Type()) {
					if code == nil {
						code = l.graph.resultCode(l.f, i, 0) // A constant nil.
					}
					e = l.codeValue(env, r, code)
				}
				if l.nils.result(l.f, i) && e != nil {
					if e = l.withNil(env, r, e, l.p.Results[i]); e == nil {
						return nil, l.fail(v, nilUnknown)
					}
				}
				if e == nil {
					return nil, l.fail(v, "unresolved return")
				}
				n.Values = append(n.Values, e)
			}
			if l.store != nil {
				n.Values = append(n.Values, l.projectRoots(env)...)
			}
			if l.p.WritableReceiver {
				n.Values = append(n.Values, env[l.f.Params[0]])
			}
			for _, p := range l.lentParameters() {
				n.Values = append(n.Values, asString(env[p]))
			}
			if l.borrow != nil {
				n.Values = append(n.Values, env[l.borrow])
			}
			if l.p.Writable {
				n.Values = append(n.Values, env[nil])
			}
			return n, nil
		}
		return nil, l.fail(inst, "unsupported SSA instruction")
	}
	return nil, fmt.Errorf("%s: missing terminator", l.f)
}

// Select every incoming value against the same predecessor snapshot.
func (l *lowering) bindPhis(from, b *ssa.BasicBlock, env bindings) (int, error) {
	start := 0
	pred := slices.Index(b.Preds, from)
	prior := maps.Clone(env)
	for _, i := range b.Instrs {
		phi, ok := i.(*ssa.Phi)
		if !ok {
			break
		}
		if pred < 0 {
			return 0, l.fail(i, "missing predecessor")
		}
		if l.ignored[phi] {
			start++
			continue
		}
		edge := phi.Edges[pred]
		e := l.frameOperand(prior, edge)
		if code := l.errorCode(phi); code != nil {
			e = l.codeValue(prior, edge, code)
		}
		if l.store != nil && types.Identical(phi.Type(), l.f.Params[0].Type()) {
			e = l.reference(prior, edge)
		}
		if e == nil {
			return 0, l.fail(i, "unresolved phi")
		}
		env[phi] = e
		if l.nils.value(phi) {
			l.setMade(env, phi, l.made(prior, edge))
		}
		l.bindInner(prior, env, phi, edge)
		start++
	}
	return start, nil
}
