package main

import (
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/lean"
)

func TestGenerate(t *testing.T) {
	srcs := roundSources(7, 40)
	if !slices.Equal(srcs, roundSources(7, 40)) {
		t.Fatal("two runs with one seed differ")
	}
	if slices.Equal(srcs, roundSources(8, 40)) {
		t.Fatal("two seeds give the same functions")
	}
	srcs, err := newChecker().settle(srcs)
	if err != nil {
		t.Fatal(err)
	}
	full, _ := compact(srcs)
	if len(full) < 30 {
		t.Fatalf("only %d of 40 functions are left", len(full))
	}
	for _, arch := range platforms {
		dir := t.TempDir()
		if err := writePackage(dir, full); err != nil {
			t.Fatal(err)
		}
		build := exec.Command("go", "build", ".")
		build.Dir = dir
		build.Env = append(os.Environ(), "GOOS=linux", "GOARCH="+arch, "CGO_ENABLED=0", "GOWORK=off", "GOFLAGS=")
		if out, err := build.CombinedOutput(); err != nil {
			t.Fatalf("%s: %v\n%s", arch, err, out)
		}
	}
}

// Every family is used, and no rule names a variable out of its scope.
func TestGrammarTypes(t *testing.T) {
	c := newChecker()
	families := map[string]int{}
	for seed := range uint64(3) {
		trees, _, err := c.check(roundSources(seed, 200))
		if err != nil {
			t.Fatal(err)
		}
		for _, x := range trees {
			for _, e := range x.errs {
				if strings.Contains(e.msg, "undefined: ") {
					t.Fatalf("%s in\n%s", e.msg, x.src)
				}
			}
			for _, m := range familyComment.FindAllStringSubmatch(x.src, -1) {
				for f := range strings.SplitSeq(m[1], ",") {
					families[f]++
				}
			}
		}
	}
	for _, f := range rules.families {
		if families[f] == 0 {
			t.Errorf("no statement of family %s", f)
		}
	}
}

func function1(body string) string {
	return "func F0" + signature + " {\n" + body + "\n}\n"
}

func TestRepair(t *testing.T) {
	src := function1("n := x + 3\ns = strings.Title(s)\nn += y\nreturn n, sum(xs), s")
	got, err := (hunt{}).repair(newChecker(), []string{src}, rand.New(rand.NewPCG(1, 1)))
	if err != nil {
		t.Fatal(err)
	}
	if len(got) != 1 || strings.Contains(got[0], "Title") {
		t.Fatalf("the refused statement is still there: %q", got)
	}
}

// A result that differs is found, made smaller and reported.
func TestShrink(t *testing.T) {
	h := hunt{inputs: 6, jobs: 1, seed: 1, tamper: func(f *function, c *call) {
		if slices.Contains(f.Words, "12345") && c.Panic == "" {
			c.Out[0].Word++
		}
	}}
	srcs := []string{
		function1("n := x\nif y > 2 {\nn += 12345\nx++\n}\nfor i := range 3 {\ny += i\n}\nreturn n + sum(xs), y, s"),
		rename(function1("return x + 1, y, s"), "F1"),
	}
	ms, err := h.compareSources(srcs, "amd64", comparison{routes: []string{"direct"}})
	if err != nil {
		t.Fatal(err)
	}
	found := differences(ms)
	if len(found) != 1 || found["F0"] == nil {
		t.Fatalf("got findings %v, want one for F0", found)
	}
	f := found["F0"]
	f.src = srcs[0]
	if err := h.shrink(newChecker(), []*finding{f}); err != nil {
		t.Fatal(err)
	}
	if n := strings.Count(f.src, "\n"); n > 5 || !strings.Contains(f.src, "12345") {
		t.Errorf("not minimal:\n%s", f.src)
	}
	s := &summary{seeds: []uint64{1}, calls: map[string]int{}, findings: []*finding{f}}
	if s.exitCode() != 1 {
		t.Error("a finding does not change the exit code")
	}
	dir := t.TempDir()
	if err := s.write(dir); err != nil {
		t.Fatal(err)
	}
	report, err := os.ReadFile(filepath.Join(dir, "report.md"))
	if err != nil || !strings.Contains(string(report), "## Wrong model 1") || !strings.Contains(string(report), "The model returns ") {
		t.Errorf("report: %v\n%s", err, report)
	}
	build := exec.Command("go", "vet", ".")
	build.Dir = filepath.Join(dir, "wrong1")
	if out, err := build.CombinedOutput(); err != nil {
		t.Errorf("the function of the report: %v\n%s", err, out)
	}
}

// One function that breaks the tool does not hide the others.
func TestBrokenFunction(t *testing.T) {
	h := hunt{inputs: 2, jobs: 1, seed: 1}
	ms, err := h.compareSources([]string{
		function1("return x, y, s"),
		rename(function1("return undefined, y, s"), "F1"),
	}, "amd64", comparison{routes: []string{"direct"}})
	if err == nil || len(ms) != 1 || ms[0].equal["eval"] != 2 {
		t.Errorf("got %d models and error %v, want one model and an error", len(ms), err)
	}
}

func TestLean(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("lean is not on PATH")
	}
	h := hunt{inputs: 6, leanInputs: 2, jobs: 2, seed: 1}
	// The second one needs the types of the values in maps in a struct first.
	held := `type held struct {
	All map[string][]point
	In  map[int]map[string]struct{}
}
` + rename(function1("h := held{map[string][]point{s: {{x, 1}}}, map[int]map[string]struct{}{y: {s: {}}}}\nreturn h.All[s][0].A, len(h.In[x]), s"), "F1")
	ms, err := h.compareSources([]string{function1("for i := range 3 {\nx += i * y\n}\nreturn x, at(xs, 1), s"), held}, "amd64", comparison{routes: routes, leanOneOf: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(ms) != 4 {
		t.Errorf("compared %d models, want 4", len(ms))
	}
	for _, m := range ms {
		if m.equal["lean"] != 2 || len(m.wrong) != 0 || m.leanError != "" {
			t.Errorf("%s: %d equal calls in Lean, %v wrong %s", m.route, m.equal["lean"], m.wrong, m.leanError)
		}
	}
}

// Lean returns the list that a rule changed after the result of the rule.
func TestChangedListInLean(t *testing.T) {
	if _, err := exec.LookPath(lean.Command()); err != nil {
		t.Skip("lean is not on PATH")
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.com/changed\n\ngo 1.26\n",
		"a.go": `package changed

type holder struct{ list []byte }

func First(xs []byte) byte { h := &holder{list: xs}; h.list[0] = 3; return xs[0] }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	ms, err := (hunt{inputs: 6, leanInputs: 4, jobs: 2, seed: 1}).compare(dir)
	if err != nil {
		t.Fatal(err)
	}
	changed := false
	for _, m := range ms {
		if m.refused != "" {
			continue
		}
		changed = changed || m.route == "rule" && m.program.Writable
		if m.equal["lean"] == 0 || len(m.wrong) != 0 || m.leanError != "" {
			t.Errorf("%s/%s: %d equal calls in Lean, %v wrong %s", m.platform, m.route, m.equal["lean"], m.wrong, m.leanError)
		}
	}
	if !changed {
		t.Error("no model of a rule returns a changed list")
	}
}

// These packages have the code of wrong models that Vergo had, and functions that
// probes for wrong models tried without finding one. Lean runs them every night.
func TestPackages(t *testing.T) {
	comparePackages(t, []string{"found", "control", "functions", "iterators", "lists", "maps", "memory", "orders", "outside", "text", "readers", "fields", "messages", "errortexts", "nillists", "results", "mixed", "services", "skipped", "programs", "writes", "rows", "filters", "grown", "pointers", "inputs", "bytes"})
}

// Keep each group within the per-test time budget on both Go versions.
func TestPackagesMore(t *testing.T) {
	comparePackages(t, []string{"parsers", "cursors", "aliases", "offsets", "registries", "lent", "nested", "logs", "mixes", "parts", "desks", "handed", "lentout", "blocks", "combined", "lentables", "owntables", "options", "clones", "fills", "extremes", "copies", "schedules", "returned", "branches", "helpers", "chained", "joined", "heldmaps", "innermaps"})
}

func comparePackages(t *testing.T, names []string) {
	t.Helper()
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			ms, err := (hunt{inputs: 12, jobs: 1, seed: 1}).compare(filepath.Join("testdata", name))
			if err != nil {
				t.Fatal(err)
			}
			accepted := 0
			for _, m := range ms {
				if m.refused == "" {
					accepted++
				}
				for _, w := range m.wrong {
					t.Errorf("%s/%s %s%v: got %s, want %s", m.platform, m.route, m.function.Name, w.call.Args, w.got, w.want)
				}
			}
			if accepted == 0 {
				t.Error("Vergo refuses every function")
			}
		})
	}
}

// With -all, wrappers give the comparison methods and private functions too.
func TestWrappers(t *testing.T) {
	ms, err := (hunt{inputs: 8, jobs: 1, seed: 1, all: true}).compare(filepath.Join("testdata", "private"))
	if err != nil {
		t.Fatal(err)
	}
	var names []string
	for _, m := range ms {
		if m.refused != "" || len(m.wrong) != 0 || m.equal["eval"] == 0 {
			t.Errorf("%s/%s %s: refused %q, wrong %v", m.platform, m.route, m.function.Name, m.refused, m.wrong)
		}
		names = append(names, m.function.Name)
	}
	slices.Sort(names)
	want := []string{"HuntFunc_next", "HuntFunc_raise", "HuntFunc_widest", "Hunt_gauge_add", "Hunt_gauge_reset", "Hunt_name_short"}
	if got := slices.Compact(names); !slices.Equal(got, want) {
		t.Errorf("compared %v, want %v", got, want)
	}
}

// A call that ends the process or never ends does not hide the others.
func TestEndlessCall(t *testing.T) {
	ms, err := (hunt{inputs: 6, jobs: 1, seed: 1}).compareSources([]string{
		function1("if y > 2 {\nfor {\nx++\n}\n}\nreturn x, y, s"),
		rename(function1("return x + 1, y, s"), "F1"),
	}, "amd64", comparison{routes: []string{"direct"}})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range ms {
		if m.refused == "" && (m.equal["eval"] == 0 || len(m.wrong) != 0) {
			t.Errorf("%s: %d equal calls, %v wrong", m.function.Name, m.equal["eval"], m.wrong)
		}
	}
}
