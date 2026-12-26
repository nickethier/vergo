package core_test

import (
	"fmt"
	"os"
	"path/filepath"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestJoinedTexts(t *testing.T) {
	dir := t.TempDir()
	source := `package texts

import (
	"fmt"
	"strings"
)

type page struct {
	path string
	size int
}

func join(a, b string) string        { return a + "." + b }
func (p page) url(host string) string { return host + "/" + p.path }

func Joined(a, b string) bool       { return join(a, b) != "" }
func Twice(a string) bool           { return join(a, a) != "" }
func Field(p page, h string) bool   { return p.url(h) != "" }
func Made(a, b string) bool         { return page{path: a + "x"}.url(b) != "" }
func Ends(a, b string) bool         { return strings.HasSuffix(join(a, b), b) }

// These join a text only in some runs.
func Branch(a string, x bool) bool {
	if x {
		return a+"." != ""
	}
	return true
}
func Late(a string, i int) bool {
	c := a[i]
	return a+"." != "" && c != 0
}
func Loop(a string, n int) bool {
	s := ""
	for i := 0; i < n; i++ {
		s += a
	}
	return s != ""
}

// pick has a branch, so nothing is known about what follows it.
func pick(a, b string) string {
	if len(a) > 3 {
		return a
	}
	return b
}
func Part(a, b string) bool { return join(pick(a, b), b) != "" }

// The length of the number is left out.
func Number(a string, n int) bool { return fmt.Sprintf("%s-%d", a, n) != "" }

// Every input fits, so there is nothing to say about the text.
func Same(a string) bool { return a+"" != "" }
`
	for name, text := range map[string]string{"go.mod": "module example.org/texts\n\ngo 1.26\n", "texts.go": source} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0644); err != nil {
			t.Fatal(err)
		}
	}
	for name, want := range map[string]string{
		"Joined": "[1+arg0+arg1]", "Twice": "[1+arg0+arg0]", "Field": "[1+arg0.0+arg1]", "Made": "[2+arg0+arg1]",
		"Ends": "[1+arg0+arg1]", "Branch": "[]", "Late": "[]", "Loop": "[]", "Part": "[]", "Number": "[1+arg0]", "Same": "[]",
	} {
		p, err := core.Load(dir, ".", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		if got := fmt.Sprint(p.JoinedTexts()); got != want {
			t.Errorf("%s: got %s, want %s", name, got, want)
		}
	}
}
