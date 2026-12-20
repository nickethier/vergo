package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"unicode"

	"github.com/nickethier/vergo/internal/core"
)

var updateCoverage = flag.Bool("update-coverage", false, "rewrite docs/language-coverage.md from testdata/spec")

const (
	specDir          = "../../testdata/spec"
	specManifest     = specDir + "/features.yaml"
	languageCoverage = "../../docs/language-coverage.md"
)

type specManifestFile struct {
	Features []specFeature `yaml:"features"`
}

type specFeature struct {
	ID       core.Feature    `yaml:"id"`
	Note     string          `yaml:"note"`
	Accepted []string        `yaml:"accepted"`
	Rejected []specRejection `yaml:"rejected"`
}

type specRejection struct {
	Probe string `yaml:"probe"`
	Stage string `yaml:"stage"`
	Code  string `yaml:"code"`
	// Feature is the blocker feature when it differs from the row, as when
	// a channel probe is first rejected at make(chan).
	Feature core.Feature `yaml:"feature"`
}

// blockerFeature is the feature scan must report for a rejected probe.
func (r specRejection) blockerFeature(row core.Feature) core.Feature {
	if r.Feature != "" {
		return r.Feature
	}
	return row
}

// specOutcome is what scan reported for one probe.
type specOutcome struct {
	Status  string
	Stage   string
	Code    string
	Feature core.Feature
	File    string
	Line    int
}

type specScanOutput struct {
	Status string `json:"status"`
	Result struct {
		Stats struct {
			LoadErrors int `json:"load_errors"`
		} `json:"stats"`
		Packages []struct {
			Symbols []struct {
				Selector    string `json:"selector"`
				Status      string `json:"status"`
				FailedStage string `json:"failed_stage"`
				Location    struct {
					File string `json:"file"`
					Line int    `json:"line"`
				} `json:"location"`
				Blocker *struct {
					Code    string       `json:"code"`
					Feature core.Feature `json:"feature"`
				} `json:"blocker"`
			} `json:"symbols"`
		} `json:"packages"`
	} `json:"result"`
}

// TestLanguageCoverage scans one probe per Go language feature and checks
// that docs/language-coverage.md is generated from the current outcomes.
func TestLanguageCoverage(t *testing.T) {
	var spec specManifestFile
	readConformance(t, specManifest, &spec)
	if err := validateSpecManifest(spec, core.Features()); err != nil {
		t.Fatalf("%s: %v", specManifest, err)
	}

	var outcomes map[string]specOutcome
	for _, arch := range []string{"386", "amd64"} {
		got := scanSpec(t, arch)
		if outcomes != nil && !maps.Equal(outcomes, got) {
			t.Fatalf("scan outcomes differ between linux/386 and linux/amd64")
		}
		outcomes = got
	}
	if err := checkSpecOutcomes(spec, outcomes); err != nil {
		t.Fatal(err)
	}

	doc := renderLanguageCoverage(spec, outcomes)
	if *updateCoverage {
		if err := os.WriteFile(languageCoverage, []byte(doc), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	committed, err := os.ReadFile(languageCoverage)
	if err != nil {
		t.Fatal(err)
	}
	if string(committed) != doc {
		t.Fatal("docs/language-coverage.md is stale; run go test ./cmd/vergo -run TestLanguageCoverage -update-coverage")
	}
}

func TestSpecManifestValidation(t *testing.T) {
	registry := []core.FeatureInfo{{ID: "type.bool"}, {ID: "type.float"}}
	good := specManifestFile{Features: []specFeature{
		{ID: "type.bool", Accepted: []string{"B"}},
		{ID: "type.float", Rejected: []specRejection{{Probe: "F", Stage: "signature", Code: "unsupported_argument"}}},
	}}
	if err := validateSpecManifest(good, registry); err != nil {
		t.Fatal(err)
	}
	for name, change := range map[string]func(*specManifestFile){
		"missing feature":   func(s *specManifestFile) { s.Features = s.Features[:1] },
		"unknown feature":   func(s *specManifestFile) { s.Features[0].ID = "type.other" },
		"duplicate feature": func(s *specManifestFile) { s.Features[1].ID = "type.bool" },
		"out of order":      func(s *specManifestFile) { s.Features[0], s.Features[1] = s.Features[1], s.Features[0] },
		"no probes":         func(s *specManifestFile) { s.Features[0].Accepted = nil },
		"no code":           func(s *specManifestFile) { s.Features[1].Rejected[0].Code = "" },
		"same feature":      func(s *specManifestFile) { s.Features[1].Rejected[0].Feature = "type.float" },
		"unknown blocker":   func(s *specManifestFile) { s.Features[1].Rejected[0].Feature = "type.other" },
		"both lists": func(s *specManifestFile) {
			s.Features[0].Rejected = []specRejection{{Probe: "B", Stage: "signature", Code: "x"}}
		},
	} {
		bad := specManifestFile{Features: slices.Clone(good.Features)}
		bad.Features[1].Rejected = slices.Clone(good.Features[1].Rejected)
		change(&bad)
		if validateSpecManifest(bad, registry) == nil {
			t.Errorf("%s: accepted %+v", name, bad)
		}
	}

	outcomes := map[string]specOutcome{
		"B": {Status: "candidate"},
		"F": {Status: "blocked", Stage: "signature", Code: "unsupported_argument", Feature: "type.float"},
	}
	if err := checkSpecOutcomes(good, outcomes); err != nil {
		t.Fatal(err)
	}
	for name, out := range map[string]map[string]specOutcome{
		"accepted probe blocked": {"B": outcomes["F"], "F": outcomes["F"]},
		"rejected probe passes":  {"B": outcomes["B"], "F": outcomes["B"]},
		"wrong code":             {"B": outcomes["B"], "F": {Status: "blocked", Stage: "signature", Code: "other", Feature: "type.float"}},
		"wrong stage":            {"B": outcomes["B"], "F": {Status: "blocked", Stage: "extraction", Code: "unsupported_argument", Feature: "type.float"}},
		"wrong feature":          {"B": outcomes["B"], "F": {Status: "blocked", Stage: "signature", Code: "unsupported_argument", Feature: "type.bool"}},
		"missing probe":          {"B": outcomes["B"]},
		"unlisted probe":         {"B": outcomes["B"], "F": outcomes["F"], "Extra": outcomes["B"]},
	} {
		if checkSpecOutcomes(good, out) == nil {
			t.Errorf("%s: accepted %+v", name, out)
		}
	}
}

func validateSpecManifest(spec specManifestFile, registry []core.FeatureInfo) error {
	if len(spec.Features) != len(registry) {
		return fmt.Errorf("lists %d features, internal/core/features.go has %d", len(spec.Features), len(registry))
	}
	for i, f := range spec.Features {
		if f.ID != registry[i].ID {
			return fmt.Errorf("feature %d is %q, want %q in registry order", i, f.ID, registry[i].ID)
		}
		if len(f.Accepted)+len(f.Rejected) == 0 {
			return fmt.Errorf("%s: no probes", f.ID)
		}
		for _, r := range f.Rejected {
			if r.Probe == "" || r.Stage == "" || r.Code == "" {
				return fmt.Errorf("%s: rejected probe needs probe, stage and code: %+v", f.ID, r)
			}
			if r.Feature == f.ID {
				return fmt.Errorf("%s: %s repeats the row feature", f.ID, r.Probe)
			}
			if r.Feature != "" && !slices.ContainsFunc(registry, func(i core.FeatureInfo) bool { return i.ID == r.Feature }) {
				return fmt.Errorf("%s: %s names unknown feature %q", f.ID, r.Probe, r.Feature)
			}
			if slices.Contains(f.Accepted, r.Probe) {
				return fmt.Errorf("%s: %s is both accepted and rejected", f.ID, r.Probe)
			}
		}
	}
	return nil
}

func checkSpecOutcomes(spec specManifestFile, outcomes map[string]specOutcome) error {
	listed := map[string]bool{}
	var errs []string
	for _, f := range spec.Features {
		for _, probe := range f.Accepted {
			listed[probe] = true
			got, ok := outcomes[probe]
			if !ok || got.Status != "candidate" {
				errs = append(errs, fmt.Sprintf("%s: %s got %+v, want candidate", f.ID, probe, got))
			}
		}
		for _, r := range f.Rejected {
			listed[r.Probe] = true
			got, ok := outcomes[r.Probe]
			want := r.blockerFeature(f.ID)
			if !ok || got.Status != "blocked" || got.Stage != r.Stage || got.Code != r.Code || got.Feature != want {
				errs = append(errs, fmt.Sprintf("%s: %s got %+v, want blocked at %s with %s on %s", f.ID, r.Probe, got, r.Stage, r.Code, want))
			}
		}
	}
	for probe := range outcomes {
		if !listed[probe] && exportedSelector(probe) {
			errs = append(errs, fmt.Sprintf("probe %s is not listed under any feature", probe))
		}
	}
	if len(errs) > 0 {
		slices.Sort(errs)
		return fmt.Errorf("spec probes disagree with scan:\n%s", strings.Join(errs, "\n"))
	}
	return nil
}

// Unexported helpers and methods of unexported types are not probes.
func exportedSelector(selector string) bool {
	for part := range strings.SplitSeq(selector, ".") {
		if part == "" || !unicode.IsUpper([]rune(part)[0]) {
			return false
		}
	}
	return true
}

func scanSpec(t *testing.T, arch string) map[string]specOutcome {
	t.Helper()
	absDir, err := filepath.Abs(specDir)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", arch)
	t.Chdir(absDir)
	var buf bytes.Buffer
	if err := run([]string{"scan", "--json", "./..."}, &buf); err != nil {
		t.Fatalf("scan failed on %s: %v\n%s", arch, err, buf.String())
	}
	var out specScanOutput
	if err := json.Unmarshal(buf.Bytes(), &out); err != nil {
		t.Fatalf("decode scan output: %v\n%s", err, buf.String())
	}
	if out.Status != "ok" || out.Result.Stats.LoadErrors != 0 || len(out.Result.Packages) != 1 {
		t.Fatalf("scan status=%q load_errors=%d packages=%d", out.Status, out.Result.Stats.LoadErrors, len(out.Result.Packages))
	}
	outcomes := map[string]specOutcome{}
	for _, sym := range out.Result.Packages[0].Symbols {
		o := specOutcome{Status: sym.Status, Stage: sym.FailedStage, File: filepath.ToSlash(sym.Location.File), Line: sym.Location.Line}
		if sym.Blocker != nil {
			o.Code, o.Feature = sym.Blocker.Code, sym.Blocker.Feature
		}
		outcomes[sym.Selector] = o
	}
	return outcomes
}

// Status of a feature, from its probes alone.
func specStatus(f specFeature) string {
	switch {
	case len(f.Rejected) == 0:
		return "✅ supported"
	case len(f.Accepted) == 0:
		return "❌ rejected"
	default:
		return "🟡 partial"
	}
}

func renderLanguageCoverage(spec specManifestFile, outcomes map[string]specOutcome) string {
	byID := map[core.Feature]specFeature{}
	counts := map[string]int{}
	for _, f := range spec.Features {
		byID[f.ID] = f
		counts[specStatus(f)]++
	}
	link := func(probe string) string {
		o := outcomes[probe]
		return fmt.Sprintf("[%s](../testdata/spec/%s#L%d)", probe, o.File, o.Line)
	}

	var b strings.Builder
	b.WriteString("<!-- Generated by TestLanguageCoverage in cmd/vergo/language_coverage_test.go. DO NOT EDIT. -->\n\n")
	b.WriteString("# Go language coverage\n\n")
	b.WriteString("This page lists which Go language features Vergo can translate to Lean. ")
	b.WriteString("Each row is backed by small probe functions in [testdata/spec](../testdata/spec), ")
	b.WriteString("and their expected outcomes are recorded in [features.yaml](../testdata/spec/features.yaml). ")
	b.WriteString("A probe is accepted when `vergo scan` reports it as a candidate on linux/386 and linux/amd64, ")
	b.WriteString("which means it was extracted and rendered. A rejected probe shows the scan stage and blocker code. ")
	b.WriteString("Scan also reports the Go feature behind each blocker (the `feature` field of a blocker in `vergo scan --json`). ")
	b.WriteString("The test checks it too, so a probe that is first blocked by a different feature says so.\n\n")
	b.WriteString("- ✅ supported: every probe is accepted. Support is still shape-based, so this means the probed shapes work, not every use.\n")
	b.WriteString("- 🟡 partial: some probes are accepted and some are rejected.\n")
	b.WriteString("- ❌ rejected: no probe is accepted.\n\n")
	b.WriteString("Feature IDs are defined in [internal/core/features.go](../internal/core/features.go). ")
	b.WriteString("To change a row, add or move a probe and its expected outcome, then run:\n\n")
	b.WriteString("```sh\ngo test ./cmd/vergo -run TestLanguageCoverage -update-coverage\n```\n\n")
	fmt.Fprintf(&b, "**Summary:** %d features: %d supported, %d partial, %d rejected.\n",
		len(spec.Features), counts["✅ supported"], counts["🟡 partial"], counts["❌ rejected"])

	for _, group := range core.FeatureGroups() {
		fmt.Fprintf(&b, "\n## %s\n\n", group)
		b.WriteString("| Feature | ID | Status | Accepted probes | Rejected probes | Notes |\n")
		b.WriteString("|---|---|---|---|---|---|\n")
		for _, info := range core.Features() {
			if info.Group != group {
				continue
			}
			f := byID[info.ID]
			accepted := make([]string, len(f.Accepted))
			for i, p := range f.Accepted {
				accepted[i] = link(p)
			}
			rejected := make([]string, len(f.Rejected))
			for i, r := range f.Rejected {
				rejected[i] = fmt.Sprintf("%s (%s: `%s`)", link(r.Probe), r.Stage, r.Code)
				if r.Feature != "" {
					rejected[i] = fmt.Sprintf("%s (%s: `%s`, first blocked by `%s`)", link(r.Probe), r.Stage, r.Code, r.Feature)
				}
			}
			fmt.Fprintf(&b, "| [%s](https://go.dev/ref/spec#%s) | `%s` | %s | %s | %s | %s |\n",
				info.Title, info.Spec, info.ID, specStatus(f),
				orDash(strings.Join(accepted, ", ")), orDash(strings.Join(rejected, ", ")), orDash(f.Note))
		}
	}
	return b.String()
}

func orDash(s string) string {
	if s == "" {
		return "—"
	}
	return s
}
