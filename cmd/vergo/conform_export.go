package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"go/build"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
)

// Populated only after strict replay reproduces the saved observations.
type regressionWitness struct {
	plans   []conform.Plan
	roots   []*core.Program
	records []conform.Record
}

func (w *regressionWitness) add(plan conform.Plan, p *core.Program, record conform.Record) {
	w.plans = append(w.plans, plan)
	w.roots = append(w.roots, p)
	w.records = append(w.records, record)
}

func exportModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("export", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	source := f.String("expect", "", "reviewed expectation source")
	out := f.String("out", "", "new Go test path")
	if err := f.Parse(args); err != nil || f.NArg() != 1 || (*source != "go" && *source != "lean") || !filepath.IsLocal(*out) || !strings.HasSuffix(*out, "_test.go") {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["export"]))
	}
	data, err := os.ReadFile(f.Arg(0))
	if err != nil {
		return nil, "", err
	}
	var header replayHeader
	if err := json.Unmarshal(data, &header); err != nil {
		return nil, "", err
	}
	pc, err := header.nativeTarget(root)
	if err != nil {
		return nil, "", err
	}
	*out = filepath.Clean(*out)
	if !matchesTestFile(filepath.Base(*out), pc.check.Platform) {
		return nil, "", fmt.Errorf("Go would ignore %s on %s", *out, pc.check.Platform)
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer dir.Close()
	if _, err := dir.Lstat(*out); err == nil {
		return nil, "", fmt.Errorf("%s: %w", *out, os.ErrExist)
	} else if !errors.Is(err, os.ErrNotExist) {
		return nil, "", err
	}

	hash := digest(data)
	var src []byte
	var runErr error
	if err := withVerificationPlatform(pc.check.Platform, func() {
		src, runErr = renderRegression(root, pc, data, *source, hash, *out)
	}); err != nil {
		return nil, "", err
	}
	if runErr != nil {
		return nil, "", runErr
	}
	// Another writer may have created the file during replay.
	file, err := dir.OpenFile(*out, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return nil, "", err
	}
	_, err = file.Write(src)
	if err = errors.Join(err, file.Close()); err != nil {
		return nil, "", err
	}
	result := map[string]string{"path": *out, "expect": *source, "artifact_sha256": hash, "platform": pc.check.Platform, "target": pc.target.Name}
	return result, fmt.Sprintf("Created %s for %s on %s using %s expectations from artifact SHA256 %s", *out, pc.target.Name, pc.check.Platform, *source, hash), nil
}

func renderRegression(root string, pc plannedCheck, data []byte, source, hash, out string) ([]byte, error) {
	// Resolve the real package, including import paths and subpackages.
	cmd := exec.Command("go", "list", "-json=Name,Dir", "--", pc.target.Package)
	cmd.Dir = root
	info, err := cmd.Output()
	if err != nil {
		return nil, err
	}
	var pkg struct{ Name, Dir string }
	if err := json.Unmarshal(info, &pkg); err != nil {
		return nil, err
	}
	dest, err := filepath.Abs(filepath.Dir(filepath.Join(root, out)))
	if err != nil {
		return nil, err
	}
	if dest != pkg.Dir {
		return nil, errors.New("export must be in the target package directory")
	}

	// Each pass starts fresh Go and Lean processes and checks the same snapshot.
	var w regressionWitness
	for range 2 {
		w = regressionWitness{}
		r := replayReport{witness: &w}
		if err := r.run(root, pc, data, false, shrinkOptions{}); err != nil {
			return nil, err
		}
	}
	return conform.RegressionTest(pkg.Name, source, hash, w.plans, w.roots, w.records)
}

// Check implicit filename constraints before replay. The generated build
// constraint already matches the selected platform.
func matchesTestFile(name, platform string) bool {
	ctx := build.Default
	ctx.GOOS, ctx.GOARCH, _ = strings.Cut(platform, "/")
	ctx.OpenFile = func(string) (io.ReadCloser, error) { return io.NopCloser(strings.NewReader("package target")), nil }
	ok, err := ctx.MatchFile(".", name)
	return err == nil && ok
}
