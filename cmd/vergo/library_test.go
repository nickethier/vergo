package main

import (
	"context"
	"errors"
	"os/exec"
	"regexp"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/check"
)

// Lean only finds the libraries that the list of imports names. An extra one
// makes a library wait for nothing.
func TestLibraryImports(t *testing.T) {
	roots := libraries{loopNeeds{}.module(), loopNeeds{true, true, true}.module(), bitsModule, numberModule, convertModule, durationModule, recursionModule(loopNeeds{}.module())}
	for _, l := range textLibraries {
		roots = append(roots, l.library)
	}
	line := regexp.MustCompile(`(?m)^import (Rule\w+)$`)
	seen := 0
	for _, l := range roots.all() {
		var written, listed []string
		for _, m := range line.FindAllStringSubmatch(l.source(), -1) {
			written = append(written, m[1])
		}
		for _, i := range l.imports {
			listed = append(listed, i.name)
		}
		slices.Sort(written)
		slices.Sort(listed)
		if !slices.Equal(written, listed) {
			t.Errorf("%s imports %v, but its list has %v", l.name, written, listed)
		}
		seen++
	}
	if seen != 31 {
		t.Errorf("%d libraries", seen)
	}
}

// A run that stops must not leave a library behind that later rules cannot use.
func TestLibraryStops(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	t.Setenv("XDG_CACHE_HOME", t.TempDir())
	l := generatedLibrary("Small", func() string { return "theorem one : 1 = 1 := rfl\n" })
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if _, err := (libraries{l}).compile(ctx); !errors.Is(err, context.Canceled) {
		t.Errorf("got %v", err)
	}
	c, err := libraries{l}.compile(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	if _, err := check.Compile(check.Module{Name: "Use", Source: "import Small\ntheorem two : 1 = 1 := one\n"}, c); err != nil {
		t.Error(err)
	}
}
