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
	roots := allLibraries()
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
	if seen != 76 {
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

// Setup builds what the rules of the module need.
func TestModuleLibraries(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	t.Chdir(dir)
	names := func() []string {
		var out []string
		for _, l := range moduleLibraries() {
			out = append(out, l.name)
		}
		return out
	}
	if got := names(); got != nil {
		t.Errorf("without a module: %v", got)
	}
	writeSetupFile(t, "go.mod", "module example.org/setup\n\ngo 1.26\n")
	writeSetupFile(t, "a.go", "package a\n\nimport \"strings\"\n\nfunc Clean(s string) string { return strings.ToLower(strings.TrimSpace(s)) }\n")
	writeSetupFile(t, "a_test.go", "package a\n")
	if got := names(); got != nil {
		t.Errorf("without a rule: %v", got)
	}
	writeSetupFile(t, "a_test.go", "package a\n\nfunc /* selected */ RuleClean(s string) bool { return len(Clean(s)) >= 0 }\n\nfunc\tRuleBits(n uint8) bool { return n&1 <= 1 }\n")
	got := moduleLibraries()
	for _, want := range []*proofLibrary{loopNeeds{trim: true}.module(), bitsModule} {
		if !slices.Contains(got, want) {
			t.Errorf("%s is missing in %v", want.name, names())
		}
	}
	if !slices.Contains(names(), "RuleCase") {
		t.Errorf("RuleCase is missing in %v", names())
	}
}

// Different loop imports give a different cache key even when the Lean
// source is identical. An identical import must have just one build lock.
func TestAllLibraryVariants(t *testing.T) {
	all := allLibraries().all()
	for _, l := range (libraries{bitsModule, wordsModule, listsModule, productModule, readersModule, numberModule,
		convertModule, durationModule, calendarModule, timeModule, floatWidths[0].module, floatWidths[1].module}) {
		if !slices.Contains(all, l) {
			t.Errorf("missing %s", l.name)
		}
	}
	for _, fold := range []bool{false, true} {
		for _, trim := range []bool{false, true} {
			for _, sort := range []bool{false, true} {
				loop := loopNeeds{fold, trim, sort}.module()
				for _, l := range (libraries{loop, insideModule(loop), twinsModule(loop), endsModule(loop), recursionModule(loop)}) {
					if !slices.Contains(all, l) {
						t.Errorf("missing %s for %v", l.name, loopNeeds{fold, trim, sort})
					}
				}
			}
		}
	}
}
