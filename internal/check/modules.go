package check

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/gotarget"
	"github.com/nickethier/vergo/internal/lean"
)

// Module is a complete Lean source unit. Name is an import name such as
// Vergo.Model, without a filename extension. Source includes its imports.
type Module struct {
	Name, Source string
}

// Compiled is a module, with the ones it imports, that many projects can import
// without building it again.
type Compiled struct {
	files []compiledFile
}

type compiledFile struct {
	path  string
	olean []byte
}

// modulePath keeps the generated filenames inside the temporary project.
// Limit the generated import names, never the syntax of the proof itself.
func modulePath(name string) (string, error) {
	parts := strings.Split(name, ".")
	for _, part := range parts {
		if part == "" {
			return "", fmt.Errorf("invalid module name %q", name)
		}
		for i, c := range part {
			if c == '_' || 'A' <= c && c <= 'Z' || 'a' <= c && c <= 'z' || i > 0 && '0' <= c && c <= '9' {
				continue
			}
			return "", fmt.Errorf("invalid module name %q", name)
		}
	}
	path := filepath.Join(parts...)
	if !filepath.IsLocal(path) {
		return "", fmt.Errorf("nonlocal module name %q", name)
	}
	return path, nil
}

// KernelLimit is what Lean prints when a tactic found a proof that Lean's kernel
// cannot follow, for example because it counts up to a large number.
const KernelLimit = "(kernel) deep recursion detected"

// StepLimit is what Lean prints when a search takes more steps than a proof
// allows. A slow computer reaches the time limit first.
const StepLimit = "maximum number of heartbeats"

// Fallback replaces a module whose compilation prints After or KernelLimit,
// usually because a quick proof did not succeed. Without After it replaces the module at once.
// It can import Library, which is only asked for when it is needed.
type Fallback struct {
	After   string
	Module  Module
	Library func() (Compiled, error)
}

// GoRuleOptions says how to prove one Go rule.
type GoRuleOptions struct {
	// Fallback, if there is one, is tried when its module fails.
	Fallback *Fallback
	// Limit bounds the time that Lean spends on the rule. Waiting for the
	// fallback's library does not count, because all rules share it. Zero leaves
	// the general limits of a project.
	Limit time.Duration
	// Spent, if set, grows by the time that counts towards Limit.
	Spent *time.Duration
	// Step, if set, hears the name of each module before Lean starts on it, and
	// LibraryStep before a wait for the fallback's library.
	Step func(module string)
}

// LibraryStep stands for the library of a fallback, which is not a module.
const LibraryStep = "library"

// proofGrace is the least time left for checking a proof once it is found. A
// proof is not thrown away because the search for it used all the time.
const proofGrace = 30 * time.Second

// Compile builds a module that imports only Lean's own library and imports.
func Compile(m Module, imports ...Compiled) (Compiled, error) {
	return compile(context.Background(), m, imports...)
}

func compile(ctx context.Context, m Module, imports ...Compiled) (Compiled, error) {
	path, err := modulePath(m.Name)
	if err != nil {
		return Compiled{}, err
	}
	p, err := newProjectIn(ctx, 0, "")
	if err != nil {
		return Compiled{}, err
	}
	defer p.close()
	p.shared = true
	if _, err := p.version(); err != nil {
		return Compiled{}, err
	}
	c := merge(imports)
	if err := p.add(c); err != nil {
		return Compiled{}, err
	}
	if output, err := p.build(path, m, true); err != nil {
		return Compiled{}, fmt.Errorf("Lean module %s failed: %w\n%s", m.Name, err, output)
	}
	olean, err := os.ReadFile(filepath.Join(p.dir, path+".olean"))
	return c.With(Compiled{files: []compiledFile{{path, olean}}}), err
}

// With is what c and other contain together. A module that both have, because
// both import it, is in there once.
func (c Compiled) With(other Compiled) Compiled {
	out := Compiled{files: slices.Clone(c.files)}
	for _, f := range other.files {
		if !slices.ContainsFunc(out.files, func(g compiledFile) bool { return g.path == f.path && bytes.Equal(g.olean, f.olean) }) {
			out.files = append(out.files, f)
		}
	}
	return out
}

func merge(cs []Compiled) Compiled {
	var out Compiled
	for _, c := range cs {
		out = out.With(c)
	}
	return out
}

// processes limits how many Lean processes prove rules or compile libraries at
// the same time. More would only slow each other down, and then a rule could
// reach its time limit because of the work for others.
var processes = make(chan struct{}, Parallel())

// Parallel is the number of rules to prove at the same time.
func Parallel() int { return min(4, max(1, runtime.NumCPU()-1)) }

// project is a temporary directory of modules that can import one another. It
// has a bounded total budget as well as a per-process limit, because it can
// include independently compiled helper proofs and support modules.
type project struct {
	platform gotarget.Platform
	ctx      context.Context
	cancel   context.CancelFunc
	dir      string
	launcher string
	env      []string
	// left is the rest of the caller's own time limit, if limited is set.
	limited bool
	left    time.Duration
	spent   time.Duration
	// shared says that builds wait for one of processes.
	shared bool
}

func newProject() (*project, error) {
	return newProjectIn(context.Background(), 10*time.Minute, "")
}

// newProjectIn has no total budget if limit is 0.
func newProjectIn(ctx context.Context, limit time.Duration, platform gotarget.Platform) (*project, error) {
	dir, err := os.MkdirTemp("", "vergo-modules-*")
	if err != nil {
		return nil, err
	}
	p := &project{dir: dir, env: lean.EnvironmentFor(platform), platform: platform}
	if limit == 0 {
		p.ctx, p.cancel = context.WithCancel(ctx)
	} else {
		p.ctx, p.cancel = context.WithTimeout(ctx, limit)
	}
	return p, nil
}

func (p *project) close() {
	p.cancel()
	os.RemoveAll(p.dir)
}

// add makes a compiled module available to the modules built after it.
func (p *project) add(c Compiled) error {
	for _, f := range c.files {
		path := filepath.Join(p.dir, f.path+".olean")
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			return err
		}
		if err := os.WriteFile(path, f.olean, 0600); err != nil {
			return err
		}
	}
	return nil
}

func (p *project) run(args ...string) (string, error) {
	limit := 8 * time.Minute // A proof of one minute has taken four on a busy CI runner.
	if p.limited {
		limit = p.left
		start := time.Now()
		defer func() {
			d := time.Since(start)
			p.left, p.spent = p.left-d, p.spent+d
		}()
	}
	ctx, cancel := context.WithTimeout(p.ctx, limit)
	defer cancel()
	if p.launcher == "" {
		path, err := lean.ResolveFor(ctx, p.platform)
		if err != nil {
			return "", err
		}
		p.launcher = path
	}
	cmd := exec.CommandContext(ctx, p.launcher, args...)
	cmd.Dir = p.dir
	cmd.Env = p.env
	// A launcher script can leave a child behind that keeps the output open.
	cmd.WaitDelay = 2 * time.Second
	b, err := cmd.CombinedOutput()
	if ctx.Err() != nil {
		err = ctx.Err()
	}
	return strings.TrimSpace(string(b)), err
}

func (p *project) version() (string, error) {
	version, err := p.run("--version")
	if err == nil && !lean.MatchesVersion(version) {
		err = fmt.Errorf("expected Lean %s, got %s", lean.Version, version)
	}
	return version, err
}

// build checks a module. Other modules can import it only if keep is set.
func (p *project) build(path string, m Module, keep bool) (string, error) {
	if err := os.MkdirAll(filepath.Join(p.dir, filepath.Dir(path)), 0700); err != nil {
		return "", err
	}
	if err := os.WriteFile(filepath.Join(p.dir, path+".lean"), []byte(m.Source), 0600); err != nil {
		return "", err
	}
	args := []string{"-DwarningAsError=true"}
	if keep {
		args = append(args, "-o", path+".olean")
	}
	if p.shared {
		select {
		case processes <- struct{}{}:
			defer func() { <-processes }()
		case <-p.ctx.Done():
			return "", p.ctx.Err()
		}
	}
	return p.run(append(args, path+".lean")...)
}

// RunModules builds modules in dependency order. The caller supplies a final
// trusted Audit module that checks the proof against the original goal and
// prints the transitive axioms of checked. Only that process can report
// success. A proof module's own #print or #eval output is never an audit.
//
// Like Run, this isolates imports and build products, not executable code.
// All Lean sources must be trusted to run with the caller's permissions.
func RunModules(ms []Module) (version, output string, err error) {
	version, output, _, err = RunModulesFor(ms, "", false)
	return version, output, err
}

func runModules(ctx context.Context, ms []Module, ruleCheck string, opts GoRuleOptions, platform gotarget.Platform) (version, output string, rule RuleVerdict, err error) {
	if len(ms) == 0 || ms[len(ms)-1].Name != "Audit" {
		return "", "", "", errors.New("expected a final Audit module")
	}
	paths := make([]string, len(ms))
	seen := make(map[string]bool, len(ms))
	for i, m := range ms {
		paths[i], err = modulePath(m.Name)
		if err != nil {
			return "", "", "", err
		}
		if seen[m.Name] {
			return "", "", "", fmt.Errorf("duplicate module %q", m.Name)
		}
		seen[m.Name] = true
	}

	total := 10 * time.Minute
	if opts.Limit > 0 {
		// The limit bounds each step. The library can take as long as it needs.
		total = 0
	}
	p, err := newProjectIn(ctx, total, platform)
	if err != nil {
		return "", "", "", err
	}
	defer p.close()

	p.limited, p.left = opts.Limit > 0, opts.Limit
	p.shared = p.limited
	if opts.Spent != nil {
		defer func() { *opts.Spent += p.spent }()
	}
	step := func(name string) {
		if opts.Step != nil {
			opts.Step(name)
		}
	}
	fallback := opts.Fallback
	version, err = p.version()
	if err != nil {
		return version, "", "", err
	}
	for i, m := range ms {
		replaces := fallback != nil && fallback.Module.Name == m.Name
		step(m.Name)
		if m.Name == "Audit" {
			p.left = max(p.left, proofGrace)
		}
		if !replaces || fallback.After != "" {
			output, err = p.build(paths[i], m, i < len(ms)-1)
			replaces = replaces && err != nil && (strings.Contains(output, fallback.After) || strings.Contains(output, KernelLimit))
		}
		if replaces {
			step(LibraryStep)
			library, e := fallback.Library()
			if e == nil {
				e = p.add(library)
			}
			if e != nil {
				return version, "", "", e
			}
			step(m.Name)
			output, err = p.build(paths[i], fallback.Module, i < len(ms)-1)
		}
		if err != nil {
			return version, output, "", fmt.Errorf("Lean module %s failed: %w", m.Name, err)
		}
	}
	if err := audit(output); err != nil {
		return version, output, "", err
	}
	if ruleCheck != "" {
		rule = RuleUnknown
		const src = "VergoRuleCheck.lean"
		if os.WriteFile(filepath.Join(p.dir, src), []byte(ruleCheck), 0600) == nil {
			if out, e := p.run(src); e == nil {
				rule = ruleVerdict(out)
			}
		}
	}
	return version, output, rule, nil
}
