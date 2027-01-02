package main

import (
	"encoding/json"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func write(t *testing.T, dir string, files map[string]string) {
	t.Helper()
	for name, text := range files {
		name = filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(name), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(name, []byte(text), 0644); err != nil {
			t.Fatal(err)
		}
	}
}

func git(t *testing.T, dir string, args ...string) string {
	t.Helper()
	cmd := exec.Command("git", append([]string{"-C", dir, "-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "commit.gpgsign=false"}, args...)...)
	cmd.Env = append(os.Environ(), "GIT_CONFIG_GLOBAL=/dev/null", "GIT_CONFIG_SYSTEM=/dev/null")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("git %v: %v\n%s", args, err, out)
	}
	return strings.TrimSpace(string(out))
}

const before = `package pay

const base = 5

const (
	low = iota + base
	high
)

type limit struct{ max int }

func (l limit) covers(x int) bool { return x < l.max }

func small(x int) bool { return x < high }

// Kept has a comment.
func RuleKept(x int) bool { return x == x }
func RuleBody(x int) bool { return Clamp(x) >= 0 }
func RuleHelper(x int) bool { return !small(x) || Clamp(x) == x }
func RuleMethod(x int) bool { return !(limit{9}).covers(x) || Clamp(x) == x }
func RuleGone(x int) bool { return true }
func Rules(x int) bool { return true }
`

// The same rules, moved and laid out in another way, with changes in one
// rule, a constant two steps away and a method.
const after = `package pay

import "testing"

func TestRuleKept(t *testing.T) {}

const base = 4

const (
	low = iota + base
	high
)

type limit struct{ max int }

func (l limit) covers(x int) bool { return x <= l.max }

func small(x int) bool { return x < high }

func RuleNew(x int) bool { return true }
func RuleBody(x int) bool { return x < 0 || Clamp(x) >= 0 }
func RuleHelper(x int) bool { return !small(x) || Clamp(x) == x }
func RuleMethod(x int) bool { return !(limit{9}).covers(x) || Clamp(x) == x }
func Rules(x int) bool { return false }
`

func TestCompareRules(t *testing.T) {
	dir := t.TempDir()
	git(t, dir, "init", "-q", "-b", "main")
	other := "package other\n\nfunc RuleOther(x int) bool { return true }\n"
	write(t, dir, map[string]string{
		"svc/go.mod": "module example.com/svc\n", "svc/pay/pay_test.go": before, "svc/pay/pay.go": "package pay\n",
		"svc/testdata/a_test.go": other, "svc/nested/go.mod": "module nested\n", "svc/nested/a_test.go": other, "other_test.go": other,
	})
	git(t, dir, "add", ".")
	git(t, dir, "commit", "-qm", "base")
	git(t, dir, "checkout", "-qb", "change")
	changed := strings.ReplaceAll(other, "true", "false")
	write(t, dir, map[string]string{
		"svc/pay/pay_test.go": after, "svc/testdata/a_test.go": changed, "svc/nested/a_test.go": changed, "other_test.go": changed,
		"svc/pay/more_test.go": "package pay\n\n// Another comment.\nfunc RuleKept(\n\tx int, // the input\n) bool {\n\treturn x == x\n}\n",
	})
	git(t, dir, "add", ".")
	git(t, dir, "commit", "-qm", "change")
	head := git(t, dir, "rev-parse", "HEAD")
	git(t, dir, "checkout", "-q", "main")
	// The base branch moves on. Its new rule is not part of the pull request.
	write(t, dir, map[string]string{"svc/late/late_test.go": "package late\n\nfunc RuleLate(x int) bool { return true }\n"})
	git(t, dir, "add", ".")
	git(t, dir, "commit", "-qm", "later")
	tip := git(t, dir, "rev-parse", "HEAD")
	git(t, dir, "merge", "-q", "--no-ff", "-m", "merge", "change")
	merge := git(t, dir, "rev-parse", "HEAD")

	repo := repository{filepath.Join(dir, "svc")}
	want := "removed RuleGone, changed RuleBody, helper RuleHelper base, helper RuleMethod covers, added RuleNew"
	for _, checkout := range []string{merge, head} {
		git(t, dir, "checkout", "-q", checkout)
		rev, err := repo.base(merge, tip)
		if err != nil {
			t.Fatal(err)
		}
		was, err := repo.rules(rev)
		if err != nil {
			t.Fatal(err)
		}
		now, err := repo.rules("HEAD")
		if err != nil {
			t.Fatal(err)
		}
		var got []string
		for _, c := range compareRules(was, now) {
			got = append(got, strings.Join(append([]string{c.Kind, c.Key.Name}, c.Helpers...), " "))
		}
		if s := strings.Join(got, ", "); s != want {
			t.Errorf("at %s: %s\nwant %s", checkout, s, want)
		}
	}

	shallow := t.TempDir()
	git(t, shallow, "clone", "-q", "--depth", "1", "file://"+dir, "copy")
	if _, err := (repository{filepath.Join(shallow, "copy", "svc")}).base(merge, tip); err == nil {
		t.Error("a checkout without the base branch was compared")
	}
}

func parse(t *testing.T, report string) *summary {
	t.Helper()
	var s summary
	if err := json.Unmarshal([]byte(report), &s.response); err != nil {
		t.Fatal(err)
	}
	return &s
}

func TestResult(t *testing.T) {
	rule := func(status string) string {
		return fmt.Sprintf(`{"package":"p","name":"RuleX","location":{"file":"x_test.go","line":3},"status":%q}`, status)
	}
	for _, tt := range []struct {
		name, report           string
		strict, allow          bool
		headline, inAnnotation string
	}{
		{"proved", `{"result":{"rules":[` + rule(proved) + `]}}`, true, true, "Vergo: 1 rule holds for every input", ""},
		{"unproved", `{"result":{"rules":[` + rule(unproved) + `]},"error":{"code":"rule_not_proved"}}`, false, true, "Vergo: no rule is broken, 1 is not proved yet", "::warning file=x_test.go,line=3,"},
		{"blocked", `{"result":{"rules":[` + rule(blocked) + `,` + rule(proved) + `]},"error":{"code":"rule_not_proved"}}`, false, true, "Vergo: no rule is broken, 1 is not proved yet", "::warning file=x_test.go,line=3,"},
		{"broken", `{"result":{"rules":[` + rule(broken) + `,` + rule(unproved) + `]},"error":{"code":"rule_broken"}}`, false, false, "Vergo: 1 rule is broken", "::error file=x_test.go,line=3,"},
		{"none", `{"result":{"rules":[]}}`, true, true, "Vergo found no rules", ""},
		{"error", `{"result":{"rules":[],"errors":[{"message":"bad","location":{"file":"a.go","line":1}}]},"error":{"code":"package_load_error","message":"failed"}}`, false, false, "Vergo could not check the rules", "::error file=a.go,line=1,"},
		{"no result", `{"result":null,"error":{"code":"try_failed","message":"timed out"}}`, false, false, "Vergo could not check the rules", "timed out"},
	} {
		for _, allow := range []bool{false, true} {
			s := parse(t, tt.report)
			s.allowUnproved = allow
			want := tt.strict
			if allow {
				want = tt.allow
			}
			if s.passed() != want {
				t.Errorf("%s, allow-unproved %v: passed %v", tt.name, allow, s.passed())
			}
			if s.headline() != tt.headline || !strings.Contains(s.markdown(), tt.headline) {
				t.Errorf("%s: %q", tt.name, s.headline())
			}
			if got := s.annotations(); !strings.Contains(got, tt.inAnnotation) {
				t.Errorf("%s: %s", tt.name, got)
			}
		}
	}
	s := summary{crashed: true, allowUnproved: true}
	if s.passed() || !strings.Contains(s.markdown(), "ended without a result") {
		t.Error("a crash passed")
	}
}

// A pull request can put any text in its inputs, comments and errors.
func TestHostileText(t *testing.T) {
	evil := "```\n</details> @nickethier [x](https://evil.example) <img src=x> ::error::x\n::error::y"
	quoted, _ := json.Marshal(evil)
	s := parse(t, fmt.Sprintf(`{"result":{"rules":[
		{"package":"p","name":"RuleA","location":{"file":"x_test.go","line":3},"status":"broken","failure":{"inputs":[{"name":"s","value":%[1]s}]}},
		{"package":"p","name":"RuleB","location":{"file":"x_test.go","line":4},"status":"not_proved","reason":{"message":%[1]s}}
	]},"error":{"code":"rule_broken"}}`, quoted))
	s.sources = map[ruleKey]ruleSource{{".", false, "RuleB"}: {Doc: evil}}
	text := s.markdown()
	outside := false
	for i, part := range strings.Split(text, "````") { // the longer fence around the input
		if i%2 == 1 {
			continue
		}
		outside = true
		for _, bad := range []string{"</details> ", "@nick", "[x](", "<img", "https://evil", "```"} {
			if strings.Contains(part, bad) {
				t.Errorf("%q is live in\n%s", bad, part)
			}
		}
	}
	if !outside || !strings.Contains(text, "````go\n") {
		t.Errorf("no longer fence in\n%s", text)
	}
	for line := range strings.Lines(s.annotations()) {
		if !strings.HasPrefix(line, "::error file=") && !strings.HasPrefix(line, "::warning file=") {
			t.Errorf("a stranger's command: %q", line)
		}
	}
}

func TestAssumptions(t *testing.T) {
	const search = "p.RuleA/Callee0/p.F searches a string with IndexByteString or CountString of internal/bytealg, which Go writes in assembly for most platforms. Vergo did not translate them. It assumes that they return the first position of the byte, or -1, and the number of times it occurs."
	s := parse(t, fmt.Sprintf(`{"result":{"rules":[
		{"package":"p","name":"RuleA","location":{"file":"x_test.go","line":3},"status":"proved","assumptions":["p.RuleA arg0 requires stable read.",%q,"Rounds to nearest."],"package_variables":["p.b","p.a"]},
		{"package":"p","name":"RuleB","location":{"file":"x_test.go","line":4},"status":"proved","assumptions":["Rounds to nearest."],"package_variables":["p.a"]}
	]}}`, search))
	text := s.markdown()
	_, assumed, ok := strings.Cut(text, "What these proofs assume")
	if !ok || strings.Count(assumed, "\n- ") != 3 || strings.Contains(assumed, "RuleA") {
		t.Errorf("assumptions in\n%s", text)
	}
	for _, want := range []string{"Go's searches for one byte", "Rounds to nearest.", "p.a, p.b."} {
		if strings.Count(assumed, want) != 1 {
			t.Errorf("no %q in\n%s", want, text)
		}
	}
}

func TestSummaryFits(t *testing.T) {
	var rules []string
	for i := range 2000 {
		rules = append(rules, fmt.Sprintf(`{"package":"p","name":"Rule%d","location":{"file":"x_test.go","line":3},"status":%q,"failure":{"inputs":[{"name":"s","value":%q}]}}`,
			i, []string{broken, unproved, proved}[i%3], strings.Repeat("é", 2000)))
	}
	s := parse(t, `{"result":{"rules":[`+strings.Join(rules, ",")+`]},"error":{"code":"rule_broken"}}`)
	text := s.markdown()
	if len(text) > 65000 {
		t.Errorf("%d bytes", len(text))
	}
	if strings.Count(text, "There is no room for") != 3 || !strings.HasSuffix(text, "</details>\n") {
		t.Errorf("unfinished summary: %s", text[len(text)-500:])
	}
	if n := strings.Count(s.annotations(), "\n"); n != 2*maxAnnotations {
		t.Errorf("%d annotations", n)
	}
}

func TestComment(t *testing.T) {
	bash, err := exec.LookPath("bash")
	if err != nil {
		t.Skip("bash is not installed")
	}
	dir := t.TempDir()
	// A gh that records its calls, lists $EXISTING and fails with $BROKEN.
	fake := `#!/bin/sh
echo "$*" >> "$CALLS"
if [ -n "$BROKEN" ]; then exit 1; fi
case "$*" in
  *--paginate*) printf "$EXISTING" ;;
  *) cat >> "$CALLS" ;;
esac
`
	if err := os.WriteFile(filepath.Join(dir, "gh"), []byte(fake), 0755); err != nil {
		t.Fatal(err)
	}
	for _, tt := range []struct {
		name string
		env  []string
		// want is text in the calls to gh, or "" for no call.
		want, output string
	}{
		{"new", nil, "api -X POST repos/o/r/issues/7/comments -F body=@- --silent\n<!-- vergo-action -->\n## Result\n", ""},
		{"update", []string{`EXISTING=11\n12\n`}, "api -X PATCH repos/o/r/issues/comments/11 -F body=@- --silent\n", ""},
		{"fork", []string{"FROM=stranger/r"}, "", "::notice"},
		{"deleted fork", []string{"FROM="}, "", "::notice"},
		{"push", []string{"GITHUB_EVENT_NAME=push"}, "", "not a pull request"},
		{"no summary", []string{"SUMMARY="}, "", "nothing to post"},
		{"no permission", []string{"BROKEN=1"}, "--paginate", "::warning"},
	} {
		calls := filepath.Join(dir, "calls "+tt.name)
		cmd := exec.Command(bash, "../../comment/comment.sh")
		cmd.Env = append(os.Environ(), append([]string{
			"PATH=" + dir + string(os.PathListSeparator) + os.Getenv("PATH"), "CALLS=" + calls, "EXISTING=", "BROKEN=",
			"GITHUB_EVENT_NAME=pull_request", "GITHUB_REPOSITORY=o/r", "FROM=o/r", "NUMBER=7", "SUMMARY=## Result",
		}, tt.env...)...)
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Errorf("%s: %v\n%s", tt.name, err, out)
		}
		got, _ := os.ReadFile(calls)
		if tt.want == "" && len(got) != 0 || !strings.Contains(string(got), tt.want) || !strings.Contains(string(out), tt.output) {
			t.Errorf("%s: called gh with\n%s\nand printed\n%s", tt.name, got, out)
		}
	}
}

func TestModels(t *testing.T) {
	root := t.TempDir()
	write(t, root, map[string]string{
		"go.mod":              "module example.org/x\n",
		"vergo.yaml":          "version: 1\ntargets:\n  - {name: m, engine: quint, spec: svc/m.qnt, module: m, invariant: safe}\n  - {name: g, engine: go-conformance, package: ./svc, tests: [TestM], implements: [m]}\n  - {name: other, package: ./p, func: F, profile: scalar, contract: C.lean, proof: P.lean}\n",
		"svc/m.qnt":           "module m {}",
		"svc/m_test.go":       "package svc\n",
		"svc/m.go":            "package svc\n",
		"other/o_test.go":     "package other\n",
		"other/unchanged.qnt": "module u {}",
	})
	if ids, apalache, err := modelTargets(root); err != nil || apalache || strings.Join(ids, " ") != "g m" {
		t.Fatal(ids, err)
	}
	if ids, _, err := modelTargets(t.TempDir()); err != nil || ids != nil {
		t.Fatal(ids, err)
	}
	apalacheRoot := t.TempDir()
	write(t, apalacheRoot, map[string]string{"vergo.yaml": "version: 1\ntargets:\n  - {name: m, engine: quint, mode: bmc, spec: m.qnt, module: m, invariant: safe, bmc_backend: apalache}\n"})
	if _, apalache, err := modelTargets(apalacheRoot); err != nil || !apalache {
		t.Fatal(apalache, err)
	}

	git(t, root, "init", "-q")
	git(t, root, "add", ".")
	git(t, root, "commit", "-qm", "base")
	write(t, root, map[string]string{
		"svc/m.qnt": "module m { }", "svc/m_test.go": "package svc // changed\n",
		"svc/m.go": "package svc // changed\n", "other/o_test.go": "package other // changed\n",
	})
	git(t, root, "commit", "-qam", "change")
	files, err := repository{root}.changedModelFiles("HEAD^")
	if err != nil || strings.Join(files, " ") != "svc/m.qnt svc/m_test.go" {
		t.Fatal(files, err)
	}

	read := func(data string) *summary {
		t.Helper()
		name := filepath.Join(t.TempDir(), "models.json")
		if err := os.WriteFile(name, []byte(data), 0644); err != nil {
			t.Fatal(err)
		}
		s := &summary{}
		if err := s.readModels(name); err != nil {
			t.Fatal(err)
		}
		return s
	}
	for _, tc := range []struct {
		name, data string
		passed     bool
		want       []string
	}{
		{"pass", `{"result":{"checks":[{"target":"m","engine":"quint","status":"simulated"},{"target":"g","engine":"go-conformance","status":"conformance_passed","report":{"artifacts":[{"status":"conformance_passed","untested_actions":["grow"]}]}}]}}`, true,
			[]string{"✅ Vergo: 2 model checks pass", "random runs of the model", "Never tested, because no run reached them: grow"}},
		{"mismatch", "{\"result\":{\"checks\":[{\"target\":\"g\",\"engine\":\"go-conformance\",\"error_code\":\"conformance_failed\",\"error\":\"long log\",\"rerun\":\"vergo verify g\",\"report\":{\"artifacts\":[{\"status\":\"mismatch\",\"error\":\"x\",\"failure\":{\"kind\":\"mismatch\",\"fields\":[{\"path\":\"x\",\"model\":\"1\",\"code\":\"``` @nick\"}]},\"timeline\":[{\"step\":0,\"action\":\"reset\",\"picks\":\"{}\",\"changes\":\"x = 0\"},{\"step\":1,\"action\":\"add\",\"picks\":\"{}\",\"call\":\"add()\",\"changes\":\"x = 1\",\"mismatch\":true}]}]}}]},\"error\":{\"message\":\"failed\"}}", false,
			[]string{"❌ Vergo: 1 model check fails", "The code and the model disagree.", "x   model 1   code ``` @nick\n", "1  add()  x = 1   <-- they differ here", "run `vergo verify g`"}},
		{"no evidence", `{"result":{"checks":[{"target":"m","engine":"quint","error_code":"tool_missing","error":"Quint not found"}]},"error":{"message":"failed"}}`, false,
			[]string{"### `m`", "Quint not found"}},
		{"bad manifest", `{"error":{"message":"invalid manifest"}}`, false, []string{"could not run the model checks", "invalid manifest"}},
		{"crash", ``, false, []string{"ended without a result"}},
		{"nothing", `{"result":{}}`, false, []string{"ended without a result"}},
	} {
		s := read(tc.data)
		text := s.markdown()
		if s.passed() != tc.passed || strings.Contains(text, "found no rules") {
			t.Errorf("%s: passed %v\n%s", tc.name, s.passed(), text)
		}
		for _, want := range tc.want {
			if !strings.Contains(text, want) {
				t.Errorf("%s: no %q in\n%s", tc.name, want, text)
			}
		}
		if failed := strings.Contains(s.annotations(), "::error"); failed == tc.passed {
			t.Errorf("%s: annotations %q", tc.name, s.annotations())
		}
	}

	s := &summary{modelsSkipped: true}
	if text := s.markdown(); !s.passed() || !strings.Contains(text, "checks that use a Quint model, which did not run here") {
		t.Error(text)
	}
	var checks []string
	for i := range 200 {
		checks = append(checks, fmt.Sprintf(`{"target":"g%d","error_code":"x","error":%q}`, i, strings.Repeat("long ", 2000)))
	}
	s = read(`{"result":{"checks":[` + strings.Join(checks, ",") + `]},"error":{"message":"failed"}}`)
	if text := s.markdown(); len(text) > maxSummary || !strings.Contains(text, "more failed checks") {
		t.Errorf("%d bytes", len(text))
	}
}

func TestRuleNames(t *testing.T) {
	src := []byte(`package example
type T int
func Rule(){}
func Ruler(){}
func Ruleé(){}
func RuleÉ(){}
func Rule_X(){}
func Rule9(){}
func (T) RuleMethod(){}
`)
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "example_test.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	p := testPackage{decls: make(map[string]*testDecl)}
	p.add(fset, file, "example_test.go", src)
	var got []string
	for name, d := range p.decls {
		if d.rule {
			got = append(got, name)
		}
	}
	slices.Sort(got)
	if !slices.Equal(got, []string{"Rule9", "Rule_X", "RuleÉ"}) {
		t.Errorf("rules: %q", got)
	}
}
