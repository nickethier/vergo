package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/pkg/shared/conformance"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

const (
	quintEngine = "quint"
	goEngine    = "go-conformance"

	// maxDetail bounds what one failed check shows, and maxModels all of them.
	maxDetail = 8000
	maxModels = 25000
)

// modelResponse is the part of vergo verify --json --full that the summary
// uses for the Quint checks in vergo.yaml.
type modelResponse struct {
	Result struct {
		Checks []modelCheck `json:"checks"`
	} `json:"result"`
	Error *struct {
		Message string `json:"message"`
	} `json:"error"`
}

type modelCheck struct {
	Target    string `json:"target"`
	Engine    string `json:"engine"`
	Spec      string `json:"spec"`
	Status    string `json:"status"`
	ErrorCode string `json:"error_code"`
	Error     string `json:"error"`
	Rerun     string `json:"rerun"`
	Report    struct {
		Artifacts []conformance.Artifact `json:"artifacts"`
	} `json:"report"`
}

func (c modelCheck) passed() bool { return c.ErrorCode == "" && c.Error == "" }

// modelTargets lists the Quint checks in vergo.yaml, and the targets that they
// need. apalache says whether one of them needs Quint, for Apalache. A module
// without vergo.yaml has none.
func modelTargets(root string) (ids []string, apalache bool, err error) {
	f, err := manifest.Load(root)
	if errors.Is(err, os.ErrNotExist) {
		return nil, false, nil
	}
	if err != nil {
		return nil, false, fmt.Errorf("%s: %w", manifest.Filename, err)
	}
	for _, t := range f.Targets {
		if t.Engine == quintEngine || t.Engine == goEngine {
			ids = append(ids, t.Name)
			ids = append(ids, t.LinkedTargets()...)
			apalache = apalache || t.BMCBackend == quint.BackendApalache
		}
	}
	slices.Sort(ids)
	return slices.Compact(ids), apalache, nil
}

// readModels reads the result of the Quint checks.
func (s *summary) readModels(file string) error {
	data, err := os.ReadFile(file)
	if err != nil {
		return err
	}
	s.models = &modelResponse{}
	if err := json.Unmarshal(data, s.models); err != nil || s.models.Error == nil && len(s.models.Result.Checks) == 0 {
		s.models = &modelResponse{}
		s.modelsCrashed = true
	}
	return nil
}

func (s *summary) failedModels() []modelCheck {
	if s.models == nil {
		return nil
	}
	return slices.DeleteFunc(slices.Clone(s.models.Result.Checks), modelCheck.passed)
}

func (s *summary) modelsPassed() bool {
	return s.models == nil || !s.modelsCrashed && s.models.Error == nil && len(s.failedModels()) == 0
}

func (s *summary) modelHeadline() string {
	n := len(s.failedModels())
	switch {
	case s.modelsPassed():
		return "Vergo: " + count(len(s.models.Result.Checks), "model check passes", "model checks pass")
	case n == 0:
		return "Vergo could not run the model checks"
	}
	return "Vergo: " + count(n, "model check fails", "model checks fail")
}

// modelSection says how the Quint checks went.
func (s *summary) modelSection() string {
	var out strings.Builder
	if s.models == nil {
		if s.modelsSkipped {
			out.WriteString("`vergo.yaml` also has checks that use a Quint model, which did not run here. Set `quint: true` on the action to run them.\n\n")
		}
		return out.String()
	}
	icon := "✅"
	if !s.modelsPassed() {
		icon = "❌"
	}
	fmt.Fprintf(&out, "## %s %s\n\n", icon, s.modelHeadline())
	switch {
	case s.modelsCrashed:
		out.WriteString("Vergo ended without a result. The log of this step has its output.\n\n")
	case len(s.failedModels()) == 0 && !s.modelsPassed():
		out.WriteString(block(s.models.Error.Message))
	default:
		out.WriteString("These checks run your Go code through steps that a [Quint](https://quint-lang.org) model chooses. They test the runs they try and do not prove the rest.\n\n")
	}
	s.changedModels(&out)
	for i, c := range s.failedModels() {
		text := c.failure()
		if out.Len()+len(text) > maxModels {
			fmt.Fprintf(&out, "There is no room for %s here. The log of this step has them.\n\n", count(len(s.failedModels())-i, "more failed check", "more failed checks"))
			break
		}
		out.WriteString(text)
	}
	var passed []string
	for _, c := range s.models.Result.Checks {
		if c.passed() {
			passed = append(passed, c.success())
		}
	}
	if len(passed) != 0 {
		out.WriteString("### Passed\n\n")
		for i, line := range passed {
			if out.Len()+len(line) > maxModels+5000 {
				fmt.Fprintf(&out, "\nAnd %s.\n", count(len(passed)-i, "more", "more"))
				break
			}
			out.WriteString(line)
		}
		out.WriteString("\n")
	}
	return out.String()
}

func (c modelCheck) failure() string {
	var out strings.Builder
	fmt.Fprintf(&out, "### %s\n\n", code(c.Target))
	detail := c.Error
	for _, a := range c.Report.Artifacts {
		if a.Status == "conformance_passed" {
			continue
		}
		if f := a.Failure; f != nil {
			head := f.Headline()
			fmt.Fprintf(&out, "%s.\n\n", strings.ToUpper(head[:1])+head[1:])
			// The answer is at the end, so drop the first steps if there is no room.
			steps := a.Timeline
			for detail = f.Text(steps); len(detail) > maxDetail && len(steps) > 1; detail = f.Text(steps) {
				steps = steps[(len(steps)+3)/4:]
			}
			break
		}
		if a.Error != "" {
			detail = a.Error
			break
		}
	}
	out.WriteString(fence("text", shortenTo(detail, maxDetail)))
	if c.Rerun != "" {
		fmt.Fprintf(&out, "To see it on your computer, run %s.\n\n", code(c.Rerun))
	}
	return out.String()
}

func (c modelCheck) success() string {
	what := "the code matched the model in every run"
	switch {
	case c.Status == "simulated":
		what = "random runs of the model found no violation"
	case c.Status == "checked_bounded":
		what = "the model has no violation within its step limit"
	case c.Engine != goEngine:
		what = "the proof holds"
	}
	line := "- **" + prose(c.Target) + "**: " + what
	for _, a := range c.Report.Artifacts {
		if len(a.UntestedActions) != 0 {
			line += "<br>⚠️ Never tested, because no run reached them: " + prose(strings.Join(a.UntestedActions, ", "))
		}
	}
	return line + "\n"
}

// changedModels lists the changed files that decide what the checks compare.
func (s *summary) changedModels(out *strings.Builder) {
	if len(s.modelFiles) == 0 {
		return
	}
	out.WriteString("**This pull request changes what these checks compare.** A weaker model or test is easier to pass.\n\n")
	for i, name := range s.modelFiles {
		if i == 20 {
			fmt.Fprintf(out, "- and %d more\n", len(s.modelFiles)-i)
			break
		}
		fmt.Fprintf(out, "- %s\n", code(name))
	}
	out.WriteString("\n")
}

// changedModelFiles finds changed models, manifests and tests of the packages
// that vergo.yaml checks against a model.
func (r repository) changedModelFiles(base string) ([]string, error) {
	out, err := r.git(nil, "diff", "--name-only", "--no-renames", "--relative", "-z", base, "HEAD")
	if err != nil {
		return nil, err
	}
	dirs := map[string]bool{}
	if f, err := manifest.Load(r.dir); err == nil {
		for _, t := range f.Targets {
			if t.Engine == goEngine {
				dirs[path.Clean(filepath.ToSlash(t.Package))] = true
			}
		}
	}
	var names []string
	for name := range strings.SplitSeq(string(out), "\x00") {
		if name == manifest.Filename || strings.HasSuffix(name, ".qnt") || strings.HasSuffix(name, "_test.go") && dirs[path.Dir(name)] {
			names = append(names, name)
		}
	}
	return names, nil
}

func (s *summary) annotateModels(add func(level, title, message string, at *core.Location)) {
	if s.modelsPassed() {
		return
	}
	failed := s.failedModels()
	if len(failed) == 0 {
		message := "Vergo ended without a result"
		if s.models.Error != nil {
			message = s.models.Error.Message
		}
		add("error", "Vergo could not run the model checks", message, nil)
	}
	for _, c := range failed {
		add("error", c.Target+" fails", "The job summary has the steps that lead to the failure.", nil)
	}
}
