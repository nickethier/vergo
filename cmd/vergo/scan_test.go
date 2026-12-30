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
	"github.com/nickethier/vergo/internal/testutil"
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
type name string
func spelled(x rune) name { return name(x) }
func count(xs []uint64) int { return len(xs) }
type State struct { Value uint64 }
func (s State) Test() bool { return s.Value > 0 }
func (s *State) reset() { s.Value = 0 }
`,
		"other/other.go":     "package other\nfunc tokenByte(x byte) bool { return x == '+' }\nfunc widen(x rune) bool { return int64(x) > 0 }\n",
		"blocked/blocked.go": "package blocked\nfunc unsupported(x complex128) bool { return x == 'a' }\n",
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
	if stats.Packages != 4 || stats.LoadErrors != 1 || stats.Candidates != 6 || stats.Blocked != 2 || stats.Probes != 7 || stats.SSAPackages != 2 || stats.AllocatedBytes == 0 {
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
	for _, name := range []string{"example.com/discover/good.count", "example.com/discover/good.tokenByte", "example.com/discover/other.tokenByte", "example.com/discover/other.widen", "(example.com/discover/good.State).Test", "(*example.com/discover/good.State).reset"} {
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
		{"example.com/discover/good.spelled", "unsupported_conversion", "good/classify.go", "name(x)", 4, true},
		{"example.com/discover/blocked.unsupported", "unsupported_argument", "blocked/blocked.go", "complex128", 2, false},
	} {
		s := symbols[tc.name]
		if s.Status != "blocked" || s.SignatureSupported != tc.signature || s.Blocker == nil || s.Blocker.Code != tc.code || s.Blocker.Location == nil || s.Blocker.Location.File != tc.file || s.Blocker.Location.Line != tc.line || !strings.Contains(s.Blocker.Message, tc.message) || s.NextAction == "" {
			t.Fatalf("unexpected blocked symbol %q: %+v (%+v)", tc.name, s, s.Blocker)
		}
	}
	var human bytes.Buffer
	if err := run([]string{"scan", "--all", "./good"}, &human); err != nil || !strings.Contains(human.String(), "unsupported_conversion (good/classify.go:4:") || !strings.Contains(human.String(), "can model 4 of 5 functions in 1 package.") {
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
	// Go has checksums to add here. The scan needs them but must not store them.
	report, status, err := scanJSON(t)
	if err != nil || status != "ok" || report.Stats.Candidates != 1 {
		t.Fatalf("scan without checksums: %s %v %+v", status, err, report)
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

func TestScanSignedArithmetic(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod":          testutil.GoMod("example.org/site"),
		"policy/guard.go": "package policy\nfunc PositiveAfterAdd(x int) bool {\n return x+1 > 0\n}\n",
	})
	t.Chdir(root)
	report, _, err := scanJSON(t)
	if err != nil || report.Stats.Candidates != 1 || report.Stats.Blocked != 0 {
		t.Fatal(err, report.Stats)
	}
	if _, _, err := explainModule(root, []string{"./policy:PositiveAfterAdd"}); err != nil {
		t.Fatal(err)
	}
}

func TestScanTupleCall(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod": testutil.GoMod("example.org/call"),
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
	if err != nil || report.Stats.Blocked != 0 || report.Stats.Candidates != 2 {
		t.Fatal(err, report.Stats)
	}
	if _, _, err := explainModule(root, []string{".:Caller"}); err != nil {
		t.Fatal(err)
	}
}

func TestDiscoverySelection(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			checkDiscoverySelection(t)
		})
	}
}

func checkDiscoverySelection(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeAuthorTestFile(t, root, "p.go", `package p
 import "slices"
 type Count uint16
 func Identity[T any](x T) T {return x}
 func Bad[T any](x T) T {println("log"); return x}
 func Triple[A,B,C any](a A,b B,c C) A {return a}
 func Custom[T interface{ID() int}](x T) int {return x.ID()}
 func Delete(x,low,high []uint64) []uint64 {
 y:=make([]uint64,len(x)); copy(y,x); return slices.Delete(y,len(low),len(high))
 }
 `)
	for _, tc := range []struct{ name, concrete, source, stage, storage string }{
		{"Identity", "Identity[uint64]", "default", "", ""},
		{"Identity[Count]", "Identity[Count]", "explicit", "", ""},
		{"Identity[Missing]", "Identity[Missing]", "explicit", "signature", ""},
		{"Triple", "Triple[uint64,uint64,uint64]", "default", "", ""},
		{"Custom", "", "requires_type_arguments", "signature", ""},
		{"Bad", "Bad[uint64]", "default", "extraction", ""},
		{"Delete", "Delete", "declaration", "", "slices.Delete"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			target := ".:" + tc.name
			report, _, err := scanJSON(t, target)
			if err != nil || len(report.Packages) != 1 || len(report.Packages[0].Symbols) != 1 {
				t.Fatalf("%v %+v", err, report)
			}
			s := report.Packages[0].Symbols[0]
			if s.ConcreteSelector != tc.concrete || s.Provenance != tc.source || s.FailedStage != tc.stage || s.InlinedStorage != tc.storage || (s.Blocker != nil) != (tc.stage != "") {
				t.Fatalf("%+v", s)
			}
			if s.Blocker == nil && !strings.Contains(s.NextAction, tc.concrete) {
				t.Fatal(s.NextAction)
			}
			var buf bytes.Buffer
			// Without types, explain cannot tell that uint64 lacks the method of Custom.
			err = run([]string{"explain", target, "--json"}, &buf)
			var e struct {
				Result authorReport `json:"result"`
			}
			if json.Unmarshal(buf.Bytes(), &e) != nil || (err != nil) != (tc.stage != "") || e.Result.FailedStage != tc.stage || len(e.Result.GoDeclarations) != 1 || e.Result.GoDeclarations[0].Selection != s.Selection && tc.name != "Custom" {
				t.Fatalf("%v %s", err, buf.String())
			}
			if tc.name != "Bad" && tc.name != "Identity[Count]" {
				return
			}
			for _, cmd := range []string{"scan", "explain"} {
				buf.Reset()
				_ = run([]string{cmd, target}, &buf)
				if !strings.Contains(buf.String(), tc.concrete) || !strings.Contains(buf.String(), tc.storage) || tc.stage != "" && !strings.Contains(buf.String(), "Failed stage "+tc.stage) {
					t.Fatal(buf.String())
				}
			}
		})
	}
}

func TestScanSuggestsRules(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod": testutil.GoMod("example.org/shop"),
		"pay/pay.go": `package pay
func Discount(cents, percent int64) int64 { return cents - cents*percent/100 }
func isDigit(r rune) bool { return r >= '0' && r <= '9' }
func Total(items [][]string) int { return len(items) }
type Account struct{ Balance int64 }
func (a *Account) Take(n int64) bool {
	if n > a.Balance { return false }
	a.Balance -= n
	return true
}
type Log struct{ size int; next *Log }
func (l *Log) Grow() { l.size++ }
`,
	})
	t.Chdir(root)
	text := func(args ...string) string {
		t.Helper()
		var b bytes.Buffer
		if err := run(append([]string{"scan"}, args...), &b); err != nil {
			t.Fatal(err, b.String())
		}
		return b.String()
	}
	out := text()
	for _, want := range []string{
		"Start with 1 function.", "1. Discount (pay/pay.go:2)", "func RuleDiscountNotNegative(cents, percent int64) bool {",
		"vergo try ./pay ", "write rules about Account.Take (pay/pay.go:6), isDigit (pay/pay.go:3)", "can model 4 of 5 functions in 1 package.", "Slices (1)", "vergo scan --all",
	} {
		if !strings.Contains(out, want) {
			t.Errorf("missing %q in\n%s", want, out)
		}
	}
	if strings.Contains(out, "vergo add") || strings.Contains(out, "unsupported_argument") {
		t.Errorf("too much detail:\n%s", out)
	}
	all := text("--all")
	for _, want := range []string{"Start with 1 function.", "blocked example.org/shop/pay.Total", "unsupported_argument (pay/pay.go:4:", "vergo add ./pkg:Func"} {
		if !strings.Contains(all, want) {
			t.Errorf("missing %q in\n%s", want, all)
		}
	}
	if one := text("./pay:Discount"); !strings.Contains(one, "RuleDiscountNotNegative") || strings.Contains(one, "vergo add") {
		t.Error(one)
	}
	if one := text("./pay:Account.Take"); !strings.Contains(one, "A Go rule can call this function.") || strings.Contains(one, "vergo add") {
		t.Error(one)
	}
	if one := text("./pay:Log.Grow"); !strings.Contains(one, "vergo add") {
		t.Error(one)
	}
	report, _, err := scanJSON(t, "--all")
	if err != nil || report.Stats.Candidates != 4 {
		t.Fatal(err, report.Stats)
	}
	writeDiscoveryFixture(t, root, map[string]string{"pay/pay_test.go": "package pay\nfunc RuleAll(c int64, r rune) bool { a := Account{c}; return Discount(c, 0) == c || isDigit(r) || a.Take(1) }\n"})
	if out := text(); !strings.Contains(out, "Your rules already call 3 functions") {
		t.Error(out)
	}
}

// A function without a model still gets a rule, for vergo try.
func TestScanSuggestsWhatTryCanTest(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod": testutil.GoMod("example.org/shop"),
		"shop.go": `package shop
import "errors"
func Weight(kilos string) (int, error) {
	x := complex(1, 0)
	for _, c := range kilos { x *= complex(float64(c-'0'), 0) }
	if kilos == "" || real(x) < 0 { return -1, errors.New("no weight") }
	return int(real(x)), nil
}
`,
	})
	t.Chdir(root)
	text := func(args ...string) string {
		t.Helper()
		var b bytes.Buffer
		if err := run(append([]string{"scan"}, args...), &b); err != nil {
			t.Fatal(err, b.String())
		}
		return b.String()
	}
	one := text(".:Weight")
	for name, out := range map[string]string{"scan": text(), "scan .:Weight": one} {
		for _, want := range []string{"Vergo cannot model this function yet", "func RuleWeightFailureReturnsZero(kilos string) bool {", "vergo try . ", "nothing else to install"} {
			if !strings.Contains(out, want) {
				t.Errorf("%s: missing %q in\n%s", name, want, out)
			}
		}
		if strings.Contains(out, "vergo verify") {
			t.Errorf("%s: a proof is not possible\n%s", name, out)
		}
	}
	if out := text(); !strings.Contains(out, "Start with 1 function.") {
		t.Error(out)
	}
	// The suggestion finds the -1.
	_, rule, _ := strings.Cut(one, "func Rule")
	rule, _, _ = strings.Cut(rule, "\nPut it")
	writeDiscoveryFixture(t, root, map[string]string{"shop_test.go": "package shop\n\nfunc Rule" + rule})
	var out bytes.Buffer
	if err := run([]string{"try"}, &out); err == nil || !strings.Contains(out.String(), "broken   RuleWeightFailureReturnsZero") {
		t.Errorf("%v\n%s", err, &out)
	}
	if one := text(".:Weight"); !strings.Contains(one, "A Go rule already calls this function.") {
		t.Error(one)
	}
}

func TestScanLeavesOutGeneratedCode(t *testing.T) {
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeDiscoveryFixture(t, root, map[string]string{
		"go.mod":  testutil.GoMod("example.org/shop"),
		"shop.go": "package shop\nfunc Total(a, b uint64) uint64 { return a + b }\n",
		"gen.go":  "// Code generated by maker. DO NOT EDIT.\n\npackage shop\nfunc GetA(a uint64) uint64 { return a }\nfunc GetB(m chan int) int { return len(m) }\n",
	})
	t.Chdir(root)
	report, _, err := scanJSON(t)
	stats := report.Stats
	if err != nil || stats.Candidates != 1 || stats.Blocked != 0 || len(stats.FeatureCounts) != 0 || stats.GeneratedSkipped != 2 || stats.GeneratedCandidates+stats.GeneratedBlocked != 0 || stats.Probes != 1 {
		t.Errorf("%v %+v", err, stats)
	}
	for _, s := range report.Packages[0].Symbols {
		if generated := strings.HasPrefix(s.Selector, "Get"); s.Generated != generated || (s.Status == "skipped") != generated {
			t.Errorf("%s: generated is %v, status is %s", s.Selector, s.Generated, s.Status)
		}
	}
	report, _, err = scanJSON(t, "--generated")
	stats = report.Stats
	if err != nil || stats.Candidates != 1 || stats.Blocked != 0 || len(stats.FeatureCounts) != 0 || stats.GeneratedSkipped != 0 || stats.GeneratedCandidates != 1 || stats.GeneratedBlocked != 1 {
		t.Errorf("--generated: %v %+v", err, stats)
	}
	for _, tc := range []struct {
		args []string
		want string
		not  string
	}{
		{nil, "Vergo can model 1 of 1 function in 1 package.\nNot checked: 2 functions in generated files. Add --generated to check them too.", "What stops the others"},
		{[]string{"--generated"}, "Not counted: 2 functions in generated files. Vergo can model 1 of them.", "Not checked"},
		{[]string{"--all", "--generated"}, "candidate example.org/shop.GetA", "Not checked"},
		{[]string{"--all-blockers"}, "candidate example.org/shop.Total", "GetB"},
		{[]string{"--all"}, "candidate example.org/shop.Total", "GetA"},
		{[]string{".:GetA"}, "candidate example.org/shop.GetA", "Not c"},
	} {
		var out bytes.Buffer
		if err := run(append([]string{"scan"}, tc.args...), &out); err != nil || !strings.Contains(out.String(), tc.want) || strings.Contains(out.String(), tc.not) {
			t.Errorf("scan %v: %v\n%s", tc.args, err, &out)
		}
	}
}
