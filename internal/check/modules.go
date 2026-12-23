package check

import (
	"context"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/lean"
)

// Module is a complete Lean source unit. Name is an import name such as
// Vergo.Model, without a filename extension. Source includes its imports.
type Module struct {
	Name, Source string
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

// RunModules builds modules in dependency order. The caller supplies a final
// trusted Audit module that checks the proof against the original goal and
// prints the transitive axioms of checked. Only that process can report
// success. A proof module's own #print or #eval output is never an audit.
//
// Like Run, this isolates imports and build products, not executable code.
// All Lean sources must be trusted to run with the caller's permissions.
func RunModules(ms []Module) (version, output string, err error) {
	version, output, _, err = runModules(ms, "")
	return version, output, err
}

func runModules(ms []Module, ruleCheck string) (version, output string, rule RuleVerdict, err error) {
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

	// A project can include independently compiled helper proofs and support
	// modules. Give it a bounded total budget as well as a per-process limit.
	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Minute)
	defer cancel()
	dir, err := os.MkdirTemp("", "vergo-modules-*")
	if err != nil {
		return "", "", "", err
	}
	defer os.RemoveAll(dir)

	env := []string{"ELAN_TOOLCHAIN=leanprover/lean4:v4.22.0", "LEAN_PATH=."}
	for _, v := range os.Environ() {
		if !strings.HasPrefix(v, "LEAN") && !strings.HasPrefix(v, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(v, "PWD=") {
			env = append(env, v)
		}
	}
	run := func(args ...string) (string, error) {
		moduleCtx, cancel := context.WithTimeout(ctx, 4*time.Minute)
		defer cancel()
		cmd := exec.CommandContext(moduleCtx, lean.Command(), args...)
		cmd.Dir = dir
		cmd.Env = env
		b, e := cmd.CombinedOutput()
		if moduleCtx.Err() != nil {
			e = moduleCtx.Err()
		}
		return strings.TrimSpace(string(b)), e
	}
	version, err = run("--version")
	if err != nil {
		return version, "", "", err
	}
	if !strings.Contains(version, "version 4.22.0,") {
		return version, "", "", fmt.Errorf("expected Lean 4.22.0, got %s", version)
	}

	for i, m := range ms {
		path := paths[i]
		src := path + ".lean"
		if err := os.MkdirAll(filepath.Join(dir, filepath.Dir(path)), 0700); err != nil {
			return version, "", "", err
		}
		if err := os.WriteFile(filepath.Join(dir, src), []byte(m.Source), 0600); err != nil {
			return version, "", "", err
		}
		args := []string{"-DwarningAsError=true"}
		if i < len(ms)-1 {
			args = append(args, "-o", path+".olean")
		}
		output, err = run(append(args, src)...)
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
		if os.WriteFile(filepath.Join(dir, src), []byte(ruleCheck), 0600) == nil {
			if out, e := run(src); e == nil {
				rule = ruleVerdict(out)
			}
		}
	}
	return version, output, rule, nil
}
