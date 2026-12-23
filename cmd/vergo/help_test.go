package main

import (
	"bytes"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
)

func TestHelp(t *testing.T) {
	docs, err := filepath.Abs("../../docs/commands.md")
	if err != nil {
		t.Fatal(err)
	}
	t.Chdir(t.TempDir()) // Help works outside a module.
	help := func(args ...string) string {
		t.Helper()
		var out bytes.Buffer
		if err := run(args, &out); err != nil {
			t.Errorf("%v: %v", args, err)
		}
		return strings.TrimSpace(out.String())
	}
	for _, args := range [][]string{nil, {"help"}, {"-h"}, {"-help"}, {"--help"}, {"help", "help"}} {
		if got := help(args...); got != everydayHelp {
			t.Errorf("%v: %s", args, got)
		}
	}
	page, err := os.ReadFile(docs)
	if err != nil {
		t.Fatal(err)
	}
	commands := append(slices.Sorted(maps.Keys(moduleHelp)), "model")
	for _, name := range append(commands, engineCommands...) {
		want := help("help", name)
		for _, flag := range []string{"-h", "-help", "--help"} {
			if got := help(name, flag); got != want || got == everydayHelp {
				t.Errorf("%s %s: %s\nwant %s", name, flag, got, want)
			}
		}
		if !strings.Contains(everydayHelp+expertHelp, "\n  vergo "+name+" ") {
			t.Errorf("no help page lists %s", name)
		}
		if !regexp.MustCompile("`vergo " + name + "[` ]").Match(page) {
			t.Errorf("docs/commands.md does not list %s", name)
		}
	}
	if help("help", "expert") != expertHelp {
		t.Error("expert help")
	}
	moduleJSON(t, "", "help", "try")
	for _, page := range []string{everydayHelp, expertHelp} {
		for line := range strings.SplitSeq(page, "\n") {
			if len(line) > 90 {
				t.Errorf("wide line: %s", line)
			}
		}
	}
}

func TestUnknownCommand(t *testing.T) {
	for in, want := range map[string]string{
		"verfy": "verify", "vreify": "verify", "Verify": "verify", "tyr": "try", "rule": "rules", "scna": "scan",
		"statsu": "status", "explian": "explain", "halp": "help", "prove": "verify", "test": "try",
		"nonsense": "", "x": "", "abc": "", "": "",
	} {
		if got := closestCommand(in); got != want {
			t.Errorf("closestCommand(%q) = %q, want %q", in, got, want)
		}
	}
	for _, args := range [][]string{{"verfy"}, {"help", "verfy"}} {
		var out bytes.Buffer
		if err := run(args, &out); err == nil || err.Error() != `unknown command "verfy". Did you mean vergo verify?` || out.Len() != 0 {
			t.Errorf("%v: %v %s", args, err, &out)
		}
	}
	moduleJSON(t, "unknown_command", "verfy")
	moduleJSON(t, "unknown_command", "nonsense")
}

func TestEngineCommandMistakes(t *testing.T) {
	for want, args := range map[string][]string{
		"check needs -func NAME":     {"check", "-pkg", "."},
		`unexpected argument "Fits"`: {"check", "Fits"},
		`unknown -profile "fast"`:    {"emit", "-func", "F", "-profile", "fast"},
		"not defined: -fnc":          {"emit", "-fnc", "F"},
	} {
		err := run(args, new(bytes.Buffer))
		if err == nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "vergo help "+args[0]) || strings.Contains(err.Error(), "\n") {
			t.Errorf("%v: %v, want %q", args, err, want)
		}
	}
}
