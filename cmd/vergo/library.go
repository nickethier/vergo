package main

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// A proofLibrary is a Lean module with facts and tactics that the proofs of rules
// import. Lean takes longer to compile most of them than to prove most rules, so
// Vergo keeps the results between runs.
type proofLibrary struct {
	name   string
	source func() string
	// imports are the libraries that the source imports, without those that they
	// import themselves.
	imports libraries

	mu       sync.Mutex // held while this library is being compiled
	finished atomic.Bool
	compiled check.Compiled
	err      error
}

type libraries []*proofLibrary

func newLibrary(name string, source *string, imports ...*proofLibrary) *proofLibrary {
	return generatedLibrary(name, func() string { return *source }, imports...)
}

func generatedLibrary(name string, source func() string, imports ...*proofLibrary) *proofLibrary {
	return &proofLibrary{name: name, source: source, imports: imports}
}

// all lists ls and what they import, imports first.
func (ls libraries) all() libraries {
	var out libraries
	seen := map[*proofLibrary]bool{}
	var visit func(libraries)
	visit = func(ls libraries) {
		for _, l := range ls {
			if !seen[l] {
				seen[l] = true
				visit(l.imports)
				out = append(out, l)
			}
		}
	}
	visit(ls)
	return out
}

// compile returns the compiled libraries with everything that they import. It
// compiles what no earlier run has left behind, several at a time.
func (ls libraries) compile(ctx context.Context) (check.Compiled, error) {
	libraryProgress.need(ls)
	return ls.build(ctx)
}

func (ls libraries) build(ctx context.Context) (check.Compiled, error) {
	built, errs := make([]check.Compiled, len(ls)), make([]error, len(ls))
	var wg sync.WaitGroup
	for i, l := range ls {
		wg.Go(func() { built[i], errs[i] = l.build(ctx) })
	}
	wg.Wait()
	var out check.Compiled
	for _, c := range built {
		out = out.With(c)
	}
	return out, errors.Join(errs...)
}

func (l *proofLibrary) build(ctx context.Context) (check.Compiled, error) {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.finished.Load() {
		return l.compiled, l.err
	}
	imports, err := l.imports.build(ctx)
	var compiled check.Compiled
	if err == nil {
		module := check.Module{Name: l.name, Source: l.source()}
		var kept bool
		if compiled, kept, err = check.Cached(module, imports); err == nil && !kept {
			libraryProgress.begin(l.name)
			compiled, err = check.CompileCached(ctx, module, imports)
			libraryProgress.end()
		}
	}
	if err != nil && ctx.Err() != nil {
		// The caller gave up, which says nothing about the library.
		return check.Compiled{}, ctx.Err()
	}
	l.compiled, l.err = compiled, err
	l.finished.Store(true)
	return compiled, err
}

// kept reports whether an earlier run has compiled ls and everything that they
// import.
func (ls libraries) kept() bool {
	compiled := map[*proofLibrary]check.Compiled{}
	for _, l := range ls.all() {
		var imports check.Compiled
		for _, i := range l.imports {
			imports = imports.With(compiled[i])
		}
		c, kept, err := check.Cached(check.Module{Name: l.name, Source: l.source()}, imports)
		if err != nil || !kept {
			return false
		}
		compiled[l] = c
	}
	return true
}

// allLibraries covers the detailed proof imports for any module. The
// transitive imports are part of a Lean cache key, so each combination
// needs its own loop module and its own dependents.
func allLibraries() libraries {
	out := libraries{listsModule, productModule, readersModule, numberModule,
		convertModule, durationModule, calendarModule, timeModule}
	for _, l := range textLibraries {
		out = append(out, l.library)
	}
	for i := range 8 {
		loop := loopNeeds{fold: i&1 != 0, trim: i&2 != 0, sort: i&4 != 0}.module()
		out = append(out, insideModule(loop), twinsModule(loop), endsModule(loop), recursionModule(loop))
	}
	return out
}

// moduleLibraries are what the proofs of the rules in this module import. It
// leaves out what it cannot find out, because vergo verify builds the rest.
func moduleLibraries() libraries {
	cwd, err := os.Getwd()
	if err != nil {
		return nil
	}
	dir, err := findModule(cwd)
	if err != nil || !mentionsRules(dir) {
		return nil
	}
	found, _, err := core.LoadRules(dir, nil)
	if err != nil {
		return nil
	}
	var out libraries
	for _, rule := range found.Rules {
		if rule.Status != core.RuleReady {
			continue
		}
		p := rule.Program
		model, interfaces, err := renderInterfaces([]*core.Program{p}, "auto", false)
		if err != nil {
			continue
		}
		root := interfaces.Functions[0]
		contract, err := ruleContract(root, initialRestrictions(p, root), clockReadings{}, p.JoinedTexts()...)
		if err != nil {
			continue
		}
		_, library := detailedProof(p, model, contract, root)
		out = append(out, library...)
	}
	return out
}

// mentionsRules reports whether a test file below dir may have a rule. Loading
// the packages of a module takes much longer.
func mentionsRules(dir string) bool {
	found := false
	filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		switch {
		case err != nil:
			return nil
		case d.IsDir() && path != dir && (d.Name() == "vendor" || d.Name() == "testdata" || strings.HasPrefix(d.Name(), ".") || strings.HasPrefix(d.Name(), "_")):
			return filepath.SkipDir
		case d.IsDir() || !strings.HasSuffix(path, "_test.go"):
			return nil
		}
		text, _ := os.ReadFile(path)
		// A comment or whitespace can separate func and the name.
		// Let the typed loader decide whether a candidate is a rule.
		if found = bytes.Contains(text, []byte("Rule")); found {
			return filepath.SkipAll
		}
		return nil
	})
	return found
}

// libraryProgress says how far the libraries are that this process needs. They
// are shared by all rules, so it is too.
var libraryProgress buildProgress

type buildProgress struct {
	mu      sync.Mutex
	needed  map[*proofLibrary]bool
	active  int // libraries that Lean is compiling
	started time.Time
	elapsed time.Duration
	misses  []string
}

func (p *buildProgress) need(ls libraries) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.needed == nil {
		p.needed = map[*proofLibrary]bool{}
	}
	for _, l := range ls.all() {
		p.needed[l] = true
	}
}

func (p *buildProgress) begin(name string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.active == 0 {
		p.started = time.Now()
	}
	p.active++
	p.misses = append(p.misses, name)
}

func (p *buildProgress) end() {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.active--
	if p.active == 0 {
		p.elapsed += time.Since(p.started)
	}
}

// libraryBuild measures wall time with at least one part compiling. Parts
// can build concurrently with each other and with a different rule's proof.
type libraryBuild struct {
	Elapsed time.Duration `json:"compile_ns"`
	Misses  []string      `json:"cache_misses,omitempty"`
}

// measure starts at a command boundary. Read the result after joining both
// the speculative loop builds and any libraries requested by the proofs.
func (p *buildProgress) measure() func() libraryBuild {
	p.mu.Lock()
	start, first := p.elapsed, len(p.misses)
	p.mu.Unlock()
	return func() libraryBuild {
		p.mu.Lock()
		defer p.mu.Unlock()
		names := slices.Clone(p.misses[first:])
		slices.Sort(names)
		return libraryBuild{Elapsed: p.elapsed - start, Misses: names}
	}
}

// status is empty while Lean compiles no library.
func (p *buildProgress) status() string {
	p.mu.Lock()
	defer p.mu.Unlock()
	if p.active == 0 {
		return ""
	}
	done := 0
	for l := range p.needed {
		if l.finished.Load() {
			done++
		}
	}
	return fmt.Sprintf("Building Vergo's proof library (%d of %d parts done)", done, len(p.needed))
}
