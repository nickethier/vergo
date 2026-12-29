package main

import (
	"errors"
	"flag"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/conformance"
	"github.com/nickethier/vergo/internal/itf"
)

type regressionEntry struct {
	Path      string `json:"path"`
	SHA256    string `json:"sha256"`
	Execution string `json:"execution_sha256"`
	Status    string `json:"status"`
	Steps     int    `json:"steps"`
	Annotated bool   `json:"annotated"`
}

type regressionReport struct {
	Target       string            `json:"target"`
	Test         string            `json:"test"`
	SourceSHA256 string            `json:"source_sha256,omitempty"`
	Expect       string            `json:"expect,omitempty"`
	Cases        []regressionEntry `json:"cases"`
}

func regressModule(root string, args []string) (any, string, error) {
	usage := moduleError("invalid_arguments", errors.New(moduleHelp["regress"]))
	if len(args) == 0 || !slices.Contains([]string{"add", "check", "list", "update"}, args[0]) {
		return nil, "", usage
	}
	op := args[0]
	f := flag.NewFlagSet("regress", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	target := f.String("target", "", "go-conformance target")
	test := f.String("test", "", "MBT test")
	var expect string
	if op == "add" {
		f.StringVar(&expect, "expect", "", "reviewed expectation")
	}
	if f.Parse(args[1:]) != nil || *target == "" || (op == "add" && (expect != "itf" || f.NArg() != 1)) || (op != "add" && f.NArg() != 0) {
		return nil, "", usage
	}
	// Snapshot the reviewed bytes before the first test invocation.
	var source []byte
	if op == "add" {
		data, err := os.ReadFile(f.Arg(0))
		if err != nil {
			return nil, "", err
		}
		source = data
	}
	cfg, name, err := selectMBT(root, *target, *test, "")
	if err != nil {
		return nil, "", err
	}
	_, dir, err := conformanceTestFiles(root, cfg.Package)
	if err != nil {
		return nil, "", err
	}
	r, err := runMBTDriver(root, cfg, conformance.ReplayRequest{Test: name, Inspect: true, Campaign: op == "update"})
	if err != nil {
		return nil, "", err
	}
	if r.Status != "inspected" || r.RegressionsDir == "" {
		return nil, "", errors.New("selected test must call mbt.Run with RegressionsDir")
	}
	if op == "update" {
		return updateRegressions(root, cfg, name, dir, r)
	}
	base, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer base.Close()
	report := regressionReport{Target: *target, Test: name, Expect: expect, Cases: []regressionEntry{}}
	var human strings.Builder
	fmt.Fprintf(&human, "%s %s historical cases (diagnostic only)\n", *target, name)
	// Each invocation uses the same trusted test and a fresh driver. Never load
	// package selectors, output directories or commands from the input file.
	replay := func(path string, data []byte) error {
		result, msg, err := replaySelected(root, cfg, name, path, data, 0)
		if err != nil {
			return fmt.Errorf("%s: %w", msg, err)
		}
		got := result.(conformance.ReplayResult)
		if got.RegressionsDir != r.RegressionsDir || got.TracesDir != r.TracesDir || got.SpecSHA256 != r.SpecSHA256 || got.Module != r.Module || got.Invariant != r.Invariant || !slices.Equal(got.Observe, r.Observe) {
			return errors.New("MBT configuration changed during replay")
		}
		return nil
	}
	seen := map[string]string{}
	snapshot := map[string]string{}
	var dirs []string
	var dest string
	for _, d := range []string{r.RegressionsDir, r.TracesDir} {
		if d == "" {
			continue
		}
		p := plannedCheck{testDir: dir}
		rel, err := p.moduleRelativeSpec(root, d)
		if err != nil {
			return nil, "", err
		}
		if dest == "" {
			dest = rel
		} else if dest == rel {
			return nil, "", errors.New("duplicate trace directory")
		}
		dirs = append(dirs, rel)
		entries, err := regressionFiles(base, rel)
		if errors.Is(err, os.ErrNotExist) && rel == dest && op == "add" {
			continue
		}
		if err != nil {
			return nil, "", err
		}
		for _, path := range entries {
			data, err := readSavedCase(base, path)
			if err != nil {
				return nil, "", err
			}
			snapshot[path] = digest(data)
			tr, err := itf.Parse(data)
			if err != nil {
				return nil, "", fmt.Errorf("%s: %w", path, err)
			}
			if len(tr.States) == 0 {
				return nil, "", fmt.Errorf("%s: empty ITF history", path)
			}
			sum := tr.ExecutionSHA256()
			if first := seen[sum]; first != "" {
				return nil, "", fmt.Errorf("duplicate execution in %s and %s", first, path)
			}
			seen[sum] = path
			binding, err := conformance.CheckBinding(tr, r)
			if errors.As(err, new(*conformance.StaleTrace)) {
				return nil, "", fmt.Errorf("%s: %w. %s", path, err, staleAdvice(*target, name))
			}
			if err != nil {
				return nil, "", fmt.Errorf("%s: %w", path, err)
			}
			if op == "add" {
				continue
			}
			status := "listed"
			if op == "check" {
				if err := replay(path, data); err != nil {
					return nil, "", fmt.Errorf("%s: %w", path, err)
				}
				status = "passed"
			}
			report.Cases = append(report.Cases, regressionEntry{path, digest(data), sum, status, len(tr.States) - 1, binding != nil})
		}
	}
	if op == "add" {
		data := source
		report.SourceSHA256 = digest(data)
		tr, err := itf.Parse(data)
		if err != nil {
			return nil, "", err
		}
		if _, err = conformance.CheckBinding(tr, r); err != nil {
			return nil, "", err
		}
		sum := tr.ExecutionSHA256()
		if first := seen[sum]; first != "" {
			return nil, "", fmt.Errorf("execution already saved in %s", first)
		}
		bound, err := conformance.BindTrace(data, r)
		if err != nil {
			return nil, "", err
		}
		for range 2 {
			if err := replay(f.Arg(0), bound); err != nil {
				return nil, "", err
			}
		}
		out, err := openRegressionDir(base, dest)
		if err != nil {
			return nil, "", err
		}
		defer out.Close()
		if err := checkSnapshot(base, dirs, snapshot); err != nil {
			return nil, "", err
		}
		filename := "case-" + sum + ".itf.json"
		path := filepath.Join(dest, filename)
		file, err := out.OpenFile(filename, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
		if err != nil {
			return nil, "", err
		}
		_, writeErr := file.Write(bound)
		if err := errors.Join(writeErr, file.Close()); err != nil {
			_ = out.Remove(filename)
			return nil, "", err
		}
		report.Cases = append(report.Cases, regressionEntry{path, digest(bound), sum, "added", len(tr.States) - 1, true})
		fmt.Fprintf(&human, "expect=itf source_sha256=%s\n", report.SourceSHA256)
	}
	if op == "check" {
		if err := checkSnapshot(base, dirs, snapshot); err != nil {
			return nil, "", err
		}
	}
	if op == "check" && len(report.Cases) == 0 {
		return nil, "", errors.New("no saved ITF cases to check")
	}
	for _, entry := range report.Cases {
		fmt.Fprintf(&human, "%s %s steps=%d annotated=%t sha256=%s\n", entry.Path, entry.Status, entry.Steps, entry.Annotated, entry.SHA256)
	}
	return report, human.String(), nil
}

// Do not redirect a promotion into a different directory via a symlink.
func regressionFiles(root *os.Root, rel string) ([]string, error) {
	current := "."
	for _, part := range strings.Split(rel, "/") {
		current = filepath.Join(current, part)
		info, err := root.Lstat(current)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			return nil, fmt.Errorf("%s must be a real directory", current)
		}
	}
	dir, err := root.Open(rel)
	if err != nil {
		return nil, err
	}
	defer dir.Close()
	entries, err := dir.ReadDir(-1)
	if err != nil {
		return nil, err
	}
	var paths []string
	for _, e := range entries {
		if !strings.HasSuffix(e.Name(), ".itf.json") {
			continue
		}
		if !e.Type().IsRegular() {
			return nil, fmt.Errorf("non-regular ITF file %q", e.Name())
		}
		paths = append(paths, filepath.Join(rel, e.Name()))
	}
	slices.Sort(paths)
	return paths, nil
}

// Detect changed membership or contents while the selected Go test ran.
func checkSnapshot(root *os.Root, dirs []string, want map[string]string) error {
	got := map[string]string{}
	for _, dir := range dirs {
		paths, err := regressionFiles(root, dir)
		if err != nil {
			return err
		}
		for _, path := range paths {
			data, err := readSavedCase(root, path)
			if err != nil {
				return err
			}
			got[path] = digest(data)
		}
	}
	if !maps.Equal(want, got) {
		return errors.New("saved cases changed during replay")
	}
	return nil
}

// Walk from a pinned module root, verifying each component before using
// the next. Never follow a substituted symlink to another output directory.
func openRegressionDir(root *os.Root, rel string) (*os.Root, error) {
	current, err := root.OpenRoot(".")
	if err != nil {
		return nil, err
	}
	for _, part := range strings.Split(rel, "/") {
		if err := current.Mkdir(part, 0755); err != nil && !errors.Is(err, os.ErrExist) {
			current.Close()
			return nil, err
		}
		info, err := current.Lstat(part)
		if err != nil || !info.IsDir() {
			current.Close()
			return nil, fmt.Errorf("unsafe regression directory %q", rel)
		}
		next, err := current.OpenRoot(part)
		current.Close()
		if err != nil {
			return nil, err
		}
		actual, err := next.Stat(".")
		if err != nil || !os.SameFile(info, actual) {
			next.Close()
			return nil, fmt.Errorf("regression directory %q changed", rel)
		}
		current = next
	}
	return current, nil
}
