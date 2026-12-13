package main

import (
	"archive/zip"
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func writeDiscoveryFixture(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for name, source := range files {
		file := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(file), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(file, []byte(source), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func scanJSON(t *testing.T, args ...string) (core.DiscoveryReport, string, error) {
	t.Helper()
	var out bytes.Buffer
	err := run(append([]string{"scan", "--json"}, args...), &out)
	var envelope struct {
		Version int                  `json:"version"`
		Command string               `json:"command"`
		Status  string               `json:"status"`
		Result  core.DiscoveryReport `json:"result"`
		Error   *moduleFailure       `json:"error"`
	}
	dec := json.NewDecoder(&out)
	if e := dec.Decode(&envelope); e != nil {
		t.Fatalf("decode scan response: %v (%v)", e, err)
	}
	if e := dec.Decode(new(any)); !errors.Is(e, io.EOF) {
		t.Fatalf("unexpected additional output: %v", e)
	}
	if envelope.Version != 1 || envelope.Command != "scan" || (envelope.Error != nil) != (err != nil) {
		t.Fatalf("unexpected scan envelope: %+v (%v)", envelope, err)
	}
	return envelope.Result, envelope.Status, err
}

func TestModuleDiscoveryPartialReport(t *testing.T) {
	t.Setenv("GOWORK", "off")
	t.Setenv("GOFLAGS", "")
	root := t.TempDir()
	const modSource = "module example.com/discover\n\ngo 1.24.0\n"
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod": modSource,
		"good/classify.go": `package good
func tokenByte(x byte) bool { return x >= '0' && x <= '9' }
func narrow(x int64) bool {
    return int32(x) > 0
}
func count(xs []uint64) int { return len(xs) }
type State struct { Value uint64 }
func (s State) Test() bool { return s.Value > 0 }
func (s *State) reset() { s.Value = 0 }
`,
		"other/other.go":     "package other\nfunc tokenByte(x byte) bool { return x == '+' }\nfunc widen(x rune) bool { return int64(x) > 0 }\n",
		"blocked/blocked.go": "package blocked\nfunc unsupported(x int16) bool { return x == 'a' }\n",
		"broken/broken.go":   "package broken\nvar _ = undefined\n",
		"nested/go.mod":      "module example.com/nested\n\ngo 1.24.0\n",
		"nested/nested.go":   "package nested\nfunc Exists(x bool) bool { return x }\n",
	})
	t.Chdir(filepath.Join(root, "good"))
	report, status, err := scanJSON(t)
	if err == nil || status != "error" || !slices.Equal(report.Patterns, []string{"./..."}) {
		t.Fatalf("unexpected scan outcome: %s %v %+v", status, err, report)
	}
	stats := report.Stats
	if stats.Packages != 4 || stats.LoadErrors != 1 || stats.Candidates != 4 || stats.Blocked != 4 || stats.Probes != 6 || stats.SSAPackages != 2 || stats.AllocatedBytes == 0 {
		t.Fatalf("unexpected scan statistics: %+v", stats)
	}
	var packageNames []string
	symbols := make(map[string]core.DiscoveredSymbol)
	for _, p := range report.Packages {
		packageNames = append(packageNames, p.Package)
		if p.Package == "example.com/discover/broken" {
			if p.Status != "load_error" || len(p.Errors) == 0 || p.Errors[0].Location == nil || p.Errors[0].Location.File != "broken/broken.go" || p.Errors[0].Location.Line != 2 || p.Errors[0].NextAction == "" {
				t.Fatalf("unexpected broken package: %+v", p)
			}
		}
		for _, s := range p.Symbols {
			symbols[s.QualifiedName] = s
		}
	}
	if !slices.Equal(packageNames, []string{"example.com/discover/blocked", "example.com/discover/broken", "example.com/discover/good", "example.com/discover/other"}) {
		t.Fatalf("unexpected package inventory: %v", packageNames)
	}
	for _, name := range []string{"example.com/discover/good.tokenByte", "example.com/discover/other.tokenByte", "example.com/discover/other.widen", "(example.com/discover/good.State).Test"} {
		s := symbols[name]
		if s.Status != "candidate" || !s.SignatureSupported || s.Blocker != nil || !strings.Contains(s.NextAction, "vergo add ") || !strings.Contains(s.NextAction, " --name ") {
			t.Fatalf("unexpected candidate %q: %+v", name, s)
		}
	}
	if method := symbols["(example.com/discover/good.State).Test"]; method.Kind != "method" || method.Selector != "State.Test" {
		t.Fatalf("unexpected value method: %+v", method)
	}
	for _, tc := range []struct {
		name, code, file, message string
		line                      int
		signature                 bool
	}{
		{"example.com/discover/good.narrow", "unsupported_conversion", "good/classify.go", "int32", 4, true},
		{"example.com/discover/good.count", "unsupported_rendering", "good/classify.go", "unsupported Lean interface", 6, true},
		{"(*example.com/discover/good.State).reset", "unsupported_receiver", "good/classify.go", "*example.com/discover/good.State", 9, false},
		{"example.com/discover/blocked.unsupported", "unsupported_argument", "blocked/blocked.go", "int16", 2, false},
	} {
		s := symbols[tc.name]
		if s.Status != "blocked" || s.SignatureSupported != tc.signature || s.Blocker == nil || s.Blocker.Code != tc.code || s.Blocker.Location == nil || s.Blocker.Location.File != tc.file || s.Blocker.Location.Line != tc.line || !strings.Contains(s.Blocker.Message, tc.message) || s.NextAction == "" {
			t.Fatalf("unexpected blocked symbol %q: %+v (%+v)", tc.name, s, s.Blocker)
		}
	}
	var human bytes.Buffer
	if err := run([]string{"scan", "./good"}, &human); err != nil || !strings.Contains(human.String(), "unsupported_conversion (good/classify.go:4:") || !strings.Contains(human.String(), "2 candidates, 3 blocked") {
		t.Fatalf("unexpected human report: %v\n%s", err, &human)
	}
	for _, file := range []string{"go.sum", "vergo.yaml", ".vergo"} {
		if _, err := os.Stat(filepath.Join(root, file)); !os.IsNotExist(err) {
			t.Fatalf("scan created %s: %v", file, err)
		}
	}
	if data, err := os.ReadFile(filepath.Join(root, "go.mod")); err != nil || string(data) != modSource {
		t.Fatalf("scan changed go.mod: %s (%v)", data, err)
	}
}

func TestModuleDiscoveryWorkspaceTags(t *testing.T) {
	workspace := t.TempDir()
	writeDiscoveryFixture(t, workspace, map[string]string{
		"go.work":                 "go 1.24.0\n\nuse (\n  ./consumer\n  ./shared\n)\n",
		"shared/go.mod":           "module example.com/shared\n\ngo 1.24.0\n",
		"shared/shared.go":        "package shared\nfunc Accept(x byte) bool { return x > 0 }\n",
		"consumer/go.mod":         "module example.com/consumer\n\ngo 1.24.0\n",
		"consumer/client/base.go": "package client\nimport \"example.com/shared\"\nfunc viaWorkspace(x byte) bool { return shared.Accept(x) }\n",
		"consumer/client/tag.go":  "//go:build vergo_fixture\n\npackage client\nfunc tagged(x byte) bool { return x > 0 }\n",
	})
	t.Setenv("GOWORK", filepath.Join(workspace, "go.work"))
	t.Setenv("GOFLAGS", "-tags=vergo_fixture")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "386")
	t.Setenv("CGO_ENABLED", "0")
	t.Chdir(filepath.Join(workspace, "consumer", "client"))
	report, status, err := scanJSON(t, "./client")
	if err != nil || status != "ok" || len(report.Packages) != 1 || report.Stats.Candidates != 2 || report.Packages[0].IntBits != 32 {
		t.Fatalf("workspace scan: %s %v %+v", status, err, report)
	}
	symbols := report.Packages[0].Symbols
	if symbols[0].Selector != "tagged" || symbols[0].Location.File != "client/tag.go" || symbols[1].Selector != "viaWorkspace" {
		t.Fatalf("unexpected tagged discovery: %+v", symbols)
	}
	t.Setenv("GOFLAGS", "")
	report, status, err = scanJSON(t, "./client")
	if err != nil || status != "ok" || report.Stats.Candidates != 1 || report.Packages[0].Symbols[0].Selector != "viaWorkspace" {
		t.Fatalf("untagged workspace scan: %s %v %+v", status, err, report)
	}
}

func TestModuleDiscoveryPreservesWorkspaceSum(t *testing.T) {
	workspace := t.TempDir()
	const dep = "example.com/scan-dependency"
	const mod = "module " + dep + "\n\ngo 1.24.0\n"
	const version = "v1.0.0"
	proxy := filepath.Join(workspace, "proxy")
	proxyVersion := dep + "/@v/" + version
	writeDiscoveryFixture(t, workspace, map[string]string{
		"go.work":         "go 1.24.0\nuse ./consumer\n",
		"consumer/go.mod": "module example.com/consumer\n\ngo 1.24.0\nrequire " + dep + " " + version + "\n",
		"consumer/use.go": "package consumer\nimport \"" + dep + "\"\nfunc Accept(x byte) bool { return dependency.Accept(x) }\n",
	})
	writeDiscoveryFixture(t, proxy, map[string]string{
		proxyVersion + ".info": `{"Version":"v1.0.0","Time":"2025-01-01T00:00:00Z"}`,
		proxyVersion + ".mod":  mod,
	})
	var archive bytes.Buffer
	w := zip.NewWriter(&archive)
	source, err := w.Create(dep + "@" + version + "/dependency.go")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := io.WriteString(source, "package dependency\nfunc Accept(x byte) bool { return x > 0 }\n"); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(proxy, proxyVersion+".zip"), archive.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}
	proxyURL := url.URL{Scheme: "file", Path: filepath.ToSlash(proxy)}
	t.Setenv("GOPROXY", proxyURL.String())
	t.Setenv("GOMODCACHE", filepath.Join(workspace, "cache"))
	t.Setenv("GONOPROXY", "none")
	t.Setenv("GOSUMDB", "off")
	t.Setenv("GOWORK", filepath.Join(workspace, "go.work"))
	t.Setenv("GOFLAGS", "-modcacherw")
	t.Chdir(filepath.Join(workspace, "consumer"))
	report, status, err := scanJSON(t)
	if err == nil || status != "error" || len(report.Errors) != 1 || !strings.Contains(report.Errors[0].Message, "updates to go.sum needed") {
		t.Fatalf("expected missing checksum diagnostic: %s %v %+v", status, err, report)
	}
	if _, err := os.Stat(filepath.Join(workspace, "go.work.sum")); !os.IsNotExist(err) {
		t.Fatalf("scan created go.work.sum: %v", err)
	}
	if out, err := exec.Command("go", "list", "-deps", "./...").CombinedOutput(); err != nil {
		t.Fatalf("refresh fixture checksums: %v\n%s", err, out)
	}
	report, status, err = scanJSON(t)
	if err != nil || status != "ok" || report.Stats.Candidates != 1 {
		t.Fatalf("scan with populated checksums: %s %v %+v", status, err, report)
	}
}

func TestScanSignedArithmeticSite(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod":          "module example.org/site\n\ngo 1.26.12\n",
		"policy/guard.go": "package policy\nfunc PositiveAfterAdd(x int) bool {\n return x+1 > 0\n}\n",
	})
	t.Chdir(root)
	report, _, err := scanJSON(t)
	if err != nil || report.Stats.Blocked != 1 {
		t.Fatal(err, report.Stats)
	}
	b := report.Packages[0].Symbols[0].Blocker
	if b == nil || b.Location == nil || b.Location.File != "policy/guard.go" || b.Location.Line != 3 || b.Location.Column != 10 || b.Location.Origin != "instruction" {
		t.Fatalf("expected the overflowing addition site, got %+v", b)
	}
	_, _, err = explainModule(root, []string{"./policy:PositiveAfterAdd"})
	if err == nil || !strings.Contains(err.Error(), "policy/guard.go:3:10:") {
		t.Fatal(err)
	}
}

func TestScanIncompatibleCallSite(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod": "module example.org/call\n\ngo 1.26.12\n",
		"edge.go": `package edge
func Pair(x uint64) (uint64,uint64) {return x,x}
func Caller(x uint64, n int) bool {
 a,b:=Pair(x)
 return a==b && n>0
}
`,
	})
	t.Chdir(root)
	report, _, err := scanJSON(t)
	if err != nil || report.Stats.Blocked != 1 || report.Stats.Candidates != 1 {
		t.Fatal(err, report.Stats)
	}
	b := report.Packages[0].Symbols[0].Blocker
	if b == nil || b.Location == nil || b.Location.File != "edge.go" || b.Location.Line != 4 || b.Location.Column != 11 || !strings.Contains(b.Message, "Caller: incompatible call to Pair: argument 1") {
		t.Fatalf("expected Pair call site, got %+v", b)
	}
}
