package core_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func writeFixture(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	for name, text := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

// The error variables of package dep are set in different ways, and package late
// changes one of them.
var dependencyVariables = map[string]string{
	"go.mod": "module example.com/shop\n\ngo 1.26\n",
	"base/base.go": `package base

import "errors"

var Base = errors.New("base")
`,
	"dep/dep.go": `package dep

import (
	"errors"

	"example.com/shop/base"
)

var (
	Plain   = errors.New("plain")
	Changed = errors.New("changed")
	Lent    = errors.New("lent")
	Late    error
	Twice   error
	Maybe   error
	Defers  error
	On      = true
)

func init() { Late = base.Base }
func init() { Twice = base.Base }
func init() { Twice = Plain }
func init() {
	if On {
		Maybe = base.Base
	}
}
func init() {
	defer func() { recover() }()
	Defers = base.Base
}
`,
	"late/late.go": `package late

import (
	"errors"

	"example.com/shop/dep"
)

func Reset()        { dep.Changed = errors.New("other") }
func Lend() *error { return &dep.Lent }
`,
	"shop.go": `package shop

import (
	"errors"

	"example.com/shop/dep"
	_ "example.com/shop/late"
)

func Plain(n int) bool   { return errors.Is(give(n), dep.Plain) }
func Late(n int) bool    { return errors.Is(give(n), dep.Late) }
func Twice(n int) bool   { return errors.Is(give(n), dep.Twice) }
func Maybe(n int) bool   { return errors.Is(give(n), dep.Maybe) }
func Defers(n int) bool  { return errors.Is(give(n), dep.Defers) }
func Changed(n int) bool { return errors.Is(give(n), dep.Changed) }
func Lent(n int) bool    { return errors.Is(give(n), dep.Lent) }

func give(n int) error {
	if n > 0 {
		return dep.Plain
	}
	return dep.Late
}
`,
}

func TestDependencyVariables(t *testing.T) {
	dir := writeFixture(t, dependencyVariables)
	for name, want := range map[string]string{
		"Plain":   "",
		"Late":    "",
		"Twice":   "package variable Twice",
		"Maybe":   "package variable Maybe",
		"Defers":  "package variable Defers",
		"Changed": "package example.com/shop/late can change it",
		"Lent":    "package example.com/shop/late can change it",
	} {
		_, err := core.Load(dir, ".", name)
		if (err == nil) != (want == "") || err != nil && !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

const textsFixture = "../hunt/testdata/errortexts"

func TestErrorTextUses(t *testing.T) {
	for name, want := range map[string]string{
		"Percent":  "a format that is not a constant",
		"Deferred": "expected acyclic scalar capture",
		"Parse":    "field Err of type error is not modeled",
		"WrapCode": "fmt.Errorf with a verb other than",
	} {
		if _, err := core.Load(textsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}

// Only a function that needs what fmt writes names the assumption about it.
func TestErrorTextAssumption(t *testing.T) {
	for name, want := range map[string]bool{"Message": false, "Code": false, "Wrap": true, "Boxed": true} {
		found := false
		for _, text := range core.ModelAssumptions([]*core.Program{evalLoad(t, textsFixture, ".", name)}) {
			found = found || strings.HasSuffix(text, core.ErrorText)
		}
		if found != want {
			t.Errorf("%s names the assumption: %v", name, found)
		}
	}
}

// Validate must reject serialized IR that reads a message where it may mean nothing.
func TestErrorTextBoundary(t *testing.T) {
	const id = "record:error"
	record := func(change func(*core.Record)) func(*core.Program) {
		return func(p *core.Program) {
			r := p.Records[id]
			change(&r)
			p.Records[id] = r
		}
	}
	message := func(p *core.Program) *core.Expr {
		return &core.Expr{Op: "field", Type: "string", ID: p.Records[id].Message, Args: []*core.Expr{{Op: "arg", Type: id}}}
	}
	for name, tc := range map[string]struct {
		want   string
		change func(*core.Program)
	}{
		"untested": {"may be nil or have a listed Kind", func(p *core.Program) {
			*p.Entry = core.Node{Kind: "return", Values: []*core.Expr{message(p)}}
		}},
		"other field": {"invalid interface record", record(func(r *core.Record) { r.Message-- })},
		"no message":  {"invalid interface record", record(func(r *core.Record) { r.Message = 0 })},
	} {
		t.Run(name, func(t *testing.T) {
			p, _ := replayModel(t, evalLoad(t, failureFixture, ".", "Text"))
			tc.change(p)
			if err := core.Validate(p); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
}
