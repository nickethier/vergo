package core

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

func TestExplainBlockers(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, source := range map[string]string{
		"go.mod": "module example.org/explain\n\ngo 1.26\n",
		"code.go": `package explain

import (
	"bytes"
	"io"
	"strings"
)

type Loader struct {
	Load func([]int) int
	Max  int
}

func Any(i int) chan int { return nil }

func open(s string) chan int             { return nil }
func Library(s string) bool              { return len(strings.Title(s)) == 2 }
func Pair(s string) bool                 { return open(s) == nil }
func Deep(s string) bool                 { return Pair(s + "x") }
func Deeper(s string) bool               { return Deep(s) }
func Cell(i, j int) int                  { return grid[i][j] }
func (l Loader) Do(x int) int            { xs := []int{x}; n := l.Load(xs); return n + xs[0] }
func read(n int, r io.ByteReader) byte          { b, _ := r.ReadByte(); return b }
func Half(x float64) float64           { return min(x, 1) }
func Header(data []byte) byte {
	var r io.ByteReader = bytes.NewReader(data)
	if len(data) > 3 {
		r = strings.NewReader("abc")
	}
	return read(1, r)
}
func Split(s string) string {
	parts := strings.Split(s, s)
	for i := 0; i < 3; i++ {
		if i < len(parts) && parts[i] == "x" {
			return "x"
		}
	}
	return ""
}

var grid = [2][2]int{{1, 2}, {3, 4}}
`,
		"code_test.go": `package explain

func RuleLibrary(s string) bool { return Library(s) }
func RulePair(s string) bool   { return Pair(s) }
func RuleDeep(s string) bool   { return Deep(s) }
func RuleDeeper(s string) bool { return Deeper(s) }
func RuleCell(i, j int) bool { return Cell(i, j) == 0 }
func RuleDo(l Loader, x int) bool { return l.Do(x) == 0 }
func RuleHalf(x float64) bool { return Half(x) == 0 }
func RuleHeader(b []byte) bool { return Header(b) == 0 }
func RuleSplit(s string) bool  { return Split(s) == "" }
func RuleAny(n int) bool {
	for i := n; i < 10; i++ {
		if Any(i) != nil {
			return false
		}
	}
	return true
}
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(source), 0644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := Rules(dir, nil)
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{
		"RulePair":    `unsupported callee: Pair(s), which calls open(s): unsupported result chan int (code.go:18)`,
		"RuleDeep":    `unsupported callee: Deep(s), which leads to open(s): unsupported result chan int (code.go:18)`,
		"RuleDeeper":  `unsupported callee: Deeper(s), which leads to open(s): unsupported result chan int (code.go:18)`,
		"RuleCell":    `unsupported callee: Cell(i, j): an element can only be read or written directly: grid[i][j] (code.go:21)`,
		"RuleDo":      `unsupported callee: l.Do(x): read of something that code from outside may have changed, because the code has handed it a pointer, slice or map to it: []int{...}[0] (code.go:22)`,
		"RuleLibrary": "", // The reason may change with language support, but not its form.
		"RuleHeader":  "",
		"RuleHalf":    "",
		"RuleSplit":   "",
		"RuleAny":     `a function with a loop cannot make this call yet: Any(i)`,
	}
	ssaName := regexp.MustCompile(`\bt[0-9]+\b|\[#|<-|SSA|phi|extract`)
	for _, rule := range report.Rules {
		if rule.Status != RuleBlocked {
			t.Errorf("%s is %s", rule.Name, rule.Status)
			continue
		}
		got := rule.Issue.Message
		if w, ok := want[rule.Name]; !ok || w != "" && got != w {
			t.Errorf("%s:\n got %s\nwant %s", rule.Name, got, w)
		}
		if rule.Name == "RuleLibrary" && !strings.HasPrefix(got, `unsupported callee: Library(s), which calls strings.Title(s): `) {
			t.Errorf("%s: %s", rule.Name, got)
		}
		if ssaName.MatchString(got) {
			t.Errorf("%s shows compiler names: %s", rule.Name, got)
		}
	}
	if len(report.Rules) != len(want) {
		t.Errorf("%d rules", len(report.Rules))
	}

	// A function of another package has a body even before it is built.
	found, err := Discover(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range found.Packages[0].Symbols {
		if s.Blocker != nil && (s.Blocker.Feature == FeatureNoBody || ssaName.MatchString(s.Blocker.Message)) {
			t.Errorf("%s: %+v", s.Selector, s.Blocker)
		}
	}
}
