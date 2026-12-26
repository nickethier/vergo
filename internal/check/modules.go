package check

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"time"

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
	path, err := modulePath(m.Name)
	if err != nil {
		return Compiled{}, err
	}
	p, err := newProject()
	if err != nil {
		return Compiled{}, err
	}
	defer p.close()
	if _, err := p.version(); err != nil {
		return Compiled{}, err
	}
	var c Compiled
	for _, i := range imports {
		if err := p.add(i); err != nil {
			return Compiled{}, err
		}
		c.files = append(c.files, i.files...)
	}
	if output, err := p.build(path, m, true); err != nil {
		return Compiled{}, fmt.Errorf("Lean module %s failed: %w\n%s", m.Name, err, output)
	}
	olean, err := os.ReadFile(filepath.Join(p.dir, path+".olean"))
	c.files = append(c.files, compiledFile{path, olean})
	return c, err
}

// With is what c and other contain together.
func (c Compiled) With(other Compiled) Compiled {
	return Compiled{files: append(slices.Clone(c.files), other.files...)}
}

// project is a temporary directory of modules that can import one another. It
// has a bounded total budget as well as a per-process limit, because it can
// include independently compiled helper proofs and support modules.
type project struct {
	ctx    context.Context
	cancel context.CancelFunc
	dir    string
	env    []string
	// left is the rest of the caller's own time limit, if limited is set.
	limited bool
	left    time.Duration
}

func newProject() (*project, error) {
	return newProjectIn(context.Background(), 10*time.Minute)
}

func newProjectIn(ctx context.Context, limit time.Duration) (*project, error) {
	dir, err := os.MkdirTemp("", "vergo-modules-*")
	if err != nil {
		return nil, err
	}
	p := &project{dir: dir, env: []string{"ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0", "LEAN_PATH=."}}
	for _, v := range os.Environ() {
		if !strings.HasPrefix(v, "LEAN") && !strings.HasPrefix(v, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(v, "PWD=") {
			p.env = append(p.env, v)
		}
	}
	p.ctx, p.cancel = context.WithTimeout(ctx, limit)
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
		defer func() { p.left -= time.Since(start) }()
	}
	ctx, cancel := context.WithTimeout(p.ctx, limit)
	defer cancel()
	cmd := exec.CommandContext(ctx, lean.Command(), args...)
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
	if err == nil && !strings.Contains(version, "version 4.22.0,") {
		err = fmt.Errorf("expected Lean 4.22.0, got %s", version)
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
	version, output, _, err = runModules(context.Background(), ms, "", GoRuleOptions{})
	return version, output, err
}

func runModules(ctx context.Context, ms []Module, ruleCheck string, opts GoRuleOptions) (version, output string, rule RuleVerdict, err error) {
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
		// The library can take as long as it needs on top of the limit.
		total += opts.Limit
	}
	p, err := newProjectIn(ctx, total)
	if err != nil {
		return "", "", "", err
	}
	defer p.close()
	p.limited, p.left = opts.Limit > 0, opts.Limit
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
