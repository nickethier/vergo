package core

import (
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"time"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// The compiler stops at the first thing that has no model. To find the next one,
// a search takes that thing out of the code and asks the compiler again, until
// the rest has a model. A hole takes the place of an expression: a call of a
// function without a body, which returns any value of the type. Its arguments are
// the calls inside the expression, so that the compiler still looks at them.
//
// The search changes the syntax of the loaded packages in memory and puts it back
// afterwards. The model of code with a hole is dropped, so none of this can reach
// a proof.

const (
	// holePackage has the functions that stand for holes. No Go package can have
	// this path.
	holePackage = "vergo holes"

	maxSearchSteps   = 60
	maxLibrarySteps  = 4 // for one call into a library
	maxSearchTime    = 30 * time.Second
	maxCompileTime   = 2 * time.Minute
	maxPieces        = 40 // changes for an error without a place
	maxSearchedParts = 12 // functions that a search enters on their own
)

// isHole reports whether f stands for code that a search took out.
func isHole(f *ssa.Function) bool {
	return f != nil && f.Pkg != nil && f.Pkg.Pkg.Path() == holePackage
}

func hasHoles(p *ssa.Program) bool { return p.ImportedPackage(holePackage) != nil }

// holeFinder returns a function that says whether f can call its way to a hole.
// It looks only at the packages, because building the code of a library takes
// long. The hole package lists those that have holes as its imports.
func holeFinder(p *ssa.Program) func(f *ssa.Function) bool {
	holes := p.ImportedPackage(holePackage)
	if holes == nil {
		return func(*ssa.Function) bool { return false }
	}
	near := map[*types.Package]bool{}
	for _, q := range holes.Pkg.Imports() {
		near[q] = true
	}
	var leads func(q *types.Package) bool
	leads = func(q *types.Package) bool {
		known, ok := near[q]
		if !ok {
			near[q] = false
			known = slices.ContainsFunc(q.Imports(), leads)
			near[q] = known
		}
		return known
	}
	return func(f *ssa.Function) bool { return f.Pkg != nil && leads(f.Pkg.Pkg) }
}

// blockerSearch lists the blockers of functions of one set of packages.
type blockerSearch struct {
	dir string
	cfg packages.Config
	// stuck is set if the compiler did not come back. It can still read the
	// syntax, so the search must not change it any more.
	stuck bool
}

// search is the state for one function.
type search struct {
	*blockerSearch
	root  *packages.Package
	all   []*packages.Package // root and what it imports
	files map[string]sourceFile

	holes *types.Package
	count int
	undo  []func()
	texts map[string]string // what each hole stands for, by its name
	lost  map[types.Object]bool

	found   []Blocker
	library map[string]int // steps inside the library, by the call that leads there
	pending []*types.Func  // functions whose calls became holes as a whole
	entered map[*types.Func]bool
}

type sourceFile struct {
	p    *packages.Package
	file *ast.File
}

func newBlockerSearch(cfg packages.Config) *blockerSearch {
	return &blockerSearch{dir: cfg.Dir, cfg: cfg}
}

// list returns the blockers of the function that decl declares in p. It is
// complete if the compiler accepts the code without them.
func (b *blockerSearch) list(p *packages.Package, decl *ast.FuncDecl, rule bool, args ...types.Type) (found []Blocker, complete bool) {
	s := &search{blockerSearch: b, root: p, files: map[string]sourceFile{}, library: map[string]int{}, entered: map[*types.Func]bool{}, lost: map[types.Object]bool{}, texts: map[string]string{}}
	packages.Visit([]*packages.Package{p}, nil, func(q *packages.Package) {
		s.all = append(s.all, q)
		for _, f := range q.Syntax {
			name := q.Fset.PositionFor(f.Package, false).Filename
			if _, ok := s.files[name]; !ok {
				s.files[name] = sourceFile{q, f}
			}
		}
	})
	obj, ok := p.TypesInfo.Defs[decl.Name].(*types.Func)
	if !ok || b.stuck {
		return nil, false
	}
	deadline := time.Now().Add(maxSearchTime)
	s.entered[obj] = true
	complete = s.run(target{p, decl, obj, args, rule, false}, deadline)
	for n := 0; len(s.pending) != 0; n++ {
		f := s.pending[0]
		s.pending = s.pending[1:]
		if s.entered[f] {
			continue
		}
		s.entered[f] = true
		q, d := s.declaration(f)
		if d == nil || d.Body == nil {
			continue
		}
		if n >= maxSearchedParts || s.stuck || !s.run(target{q, d, f, nil, false, true}, deadline) {
			complete = false
		}
	}
	return s.found, complete
}

func (s *search) declaration(f *types.Func) (*packages.Package, *ast.FuncDecl) {
	for _, q := range s.all {
		if q.Types != f.Pkg() {
			continue
		}
		for _, file := range q.Syntax {
			for _, d := range file.Decls {
				if decl, ok := d.(*ast.FuncDecl); ok && q.TypesInfo.Defs[decl.Name] == f {
					return q, decl
				}
			}
		}
	}
	return nil, nil
}

// target is the function that a search starts with.
type target struct {
	p    *packages.Package
	decl *ast.FuncDecl
	obj  *types.Func
	args []types.Type
	rule bool
	// alone is set for a function that the search enters because its calls are
	// gone. The compiler might accept it for the arguments of those calls.
	alone bool
}

// run takes out one blocker after the other. It reports whether the rest has a
// model.
func (s *search) run(t target, deadline time.Time) bool {
	s.holes = types.NewPackage(holePackage, "holes")
	s.holes.MarkComplete()
	defer func() { s.revert(0) }()
	err := s.lower(&t)
	for range maxSearchSteps {
		if err == nil || s.stuck {
			return !s.stuck
		}
		next, blocker, ok := s.step(&t, err, deadline)
		if blocker != nil {
			s.add(*blocker)
		}
		if !ok {
			return false
		}
		err = next
	}
	return err == nil && !s.stuck
}

func (s *search) add(b Blocker) {
	if !slices.ContainsFunc(s.found, func(x Blocker) bool { return x.Fix == b.Fix && x.Message == b.Message && x.Via == b.Via }) {
		s.found = append(s.found, b)
	}
}

// revert takes back all changes after the first n.
func (s *search) revert(n int) {
	if s.stuck {
		return
	}
	for _, f := range slices.Backward(s.undo[n:]) {
		f()
	}
	s.undo = s.undo[:n]
}

// lower asks the compiler about the target. The SSA builder can wait without end
// after a crash, see newAuditor.
func (s *search) lower(t *target) error {
	done := make(chan error, 1)
	go func() { done <- s.compile(*t) }()
	select {
	case err := <-done:
		return err
	case <-time.After(maxCompileTime):
		s.stuck = true
		return errStuck
	}
}

var errStuck = errors.New("the compiler did not finish")

func (s *search) compile(t target) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("%w (%v)", errCompilerCrash, r)
		}
	}()
	prog, src := allPackages([]*packages.Package{t.p})
	prog.CreatePackage(s.holes, nil, nil, true)
	if src[0] == nil {
		return errors.New("missing SSA package")
	}
	src[0].Build()
	known := sourcesOf([]*packages.Package{t.p}, s.cfg)
	f := prog.FuncValue(t.obj)
	if f == nil {
		return errors.New("missing SSA function")
	}
	if t.rule {
		_, err = modelRule(known, f, t.p.TypesSizes)
	} else {
		_, err = lowerNext(known, f, t.p.TypesSizes, t.args...)
	}
	return err
}

// errorFrame is one place in an error, which leads from a call in the target down
// to the cause.
type errorFrame struct {
	at      token.Position
	message string
	feature Feature
}

func framesOf(err error) []errorFrame {
	var out []errorFrame
	cause := err
	for call, next := calleeError(cause); call != nil; call, next = calleeError(cause) {
		out = append(out, errorFrame{call.position, call.message, call.feature})
		cause = next
	}
	var op *instructionError
	if errors.As(cause, &op) {
		return append(out, errorFrame{op.position, op.message, op.feature})
	}
	return append(out, errorFrame{message: cause.Error()})
}

func sameError(a, b error) bool { return b != nil && a.Error() == b.Error() }

// step takes out what err is about. It returns the next error, and what to
// report.
func (s *search) step(t *target, err error, deadline time.Time) (next error, found *Blocker, ok bool) {
	frames := framesOf(err)
	own := -1 // the last frame in the module
	for i, f := range frames {
		if f.at.Filename != "" && inside(s.dir, f.at) {
			own = i
		}
	}
	blocker := s.describe(t, frames, own)
	last := frames[len(frames)-1]
	if strings.Contains(last.message, outsideResult) && s.namesHole(last.message) {
		blocker = nil // The type of a hole has no model, which an earlier blocker says.
	}
	if len(frames) == 1 && last.at.Filename == "" && s.withSignature(t, last.message) {
		if next := s.lower(t); next == nil || !sameError(err, next) {
			return next, blocker, true
		}
	}
	try := func(c change) bool {
		undone := len(s.undo)
		hole := c.apply()
		next = s.lower(t)
		if s.stuck {
			return false
		}
		if next == nil || !sameError(err, next) && !s.stuckAt(next, hole) {
			s.pending = append(s.pending, c.skipped...)
			if c.follows {
				blocker = nil // It is only a use of what an earlier blocker made.
			} else if c.at.IsValid() && own < 0 && blocker != nil {
				blocker.Location = discoveryLocation(s.dir, t.p.Fset.PositionFor(c.at, false), "instruction")
			}
			return true
		}
		s.revert(undone)
		return false
	}
	first := len(frames) - 1
	if own >= 0 && own < first {
		boundary := fmt.Sprint(frames[own].at)
		if s.library[boundary] >= maxLibrarySteps {
			first = own
		}
		s.library[boundary]++
	}
	for i := first; i >= 0; i-- {
		if frames[i].at.Filename == "" {
			continue
		}
		for _, c := range s.changes(t, frames[i]) {
			if s.stuck || time.Now().After(deadline) {
				return nil, blocker, false
			}
			if try(c) {
				return next, blocker, true
			}
		}
	}
	for i, c := range s.pieces(t) {
		if i >= maxPieces || s.stuck || time.Now().After(deadline) {
			break
		}
		if try(c) {
			return next, blocker, true
		}
	}
	return nil, blocker, false
}

// stuckAt rejects a trial that crashed or failed on the hole itself.
func (s *search) stuckAt(err error, hole string) bool {
	if errors.Is(err, errCompilerCrash) {
		return true
	}
	if hole == "" {
		return false
	}
	for _, f := range framesOf(err) {
		if strings.Contains(f.message, hole) {
			return true
		}
	}
	return false
}

func (s *search) namesHole(message string) bool {
	for name := range s.texts {
		if strings.Contains(message, name+"()") {
			return true
		}
	}
	return false
}

// describe turns an error into what to report. own is the last place in the
// module, or -1.
func (s *search) describe(t *target, frames []errorFrame, own int) *Blocker {
	last := frames[len(frames)-1]
	b := &Blocker{Source: sourceCompiler, Alone: t.alone, Fix: Fix(cmp.Or(last.feature, messageFeature(last.message), Feature(FixUntagged)))}
	message := plainReason(last.message)
	if function, rest, ok := strings.Cut(message, ": "); ok && last.at.Filename == "" && !strings.Contains(function, " ") {
		message = rest
	}
	at := t.p.Fset.PositionFor(t.obj.Pos(), false)
	if own >= 0 {
		at = frames[own].at
	}
	if own < len(frames)-1 && last.at.Filename != "" && !inside(s.dir, last.at) {
		message += fmt.Sprintf(" (%s:%d)", baseName(last.at.Filename), last.at.Line)
	}
	if own >= 0 && own < len(frames)-1 {
		b.Fix = FixExternalCall
		message = strings.TrimPrefix(frames[own].message, "unsupported callee: ") + ": " + message
	}
	for name, text := range s.texts {
		message = strings.ReplaceAll(message, name+"()", text)
	}
	b.Message = message
	b.Location = discoveryLocation(s.dir, at, "instruction")
	return b
}

func baseName(file string) string { return file[strings.LastIndexAny(file, `/\`)+1:] }
