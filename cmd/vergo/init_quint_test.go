package main

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strings"
	"testing"
)

func TestInitQuint(t *testing.T) {
	root := newMultiEngineModule(t)
	mod := readModuleFile(t, root, "go.mod")
	moduleJSON(t, "invalid_arguments", "init-quint", "extra")
	moduleJSON(t, "", "init-quint", "--help")
	var out struct {
		Files, Commands []string
		Next            string
	}
	if err := json.Unmarshal(moduleJSON(t, "", "init-quint"), &out); err != nil || len(out.Files) != 6 || out.Next == "" {
		t.Fatal(err, out)
	}
	for _, path := range out.Files {
		if readModuleFile(t, root, path) == "" {
			t.Fatalf("empty file %s", path)
		}
	}
	// The printed commands and the walkthrough must agree.
	readme := readModuleFile(t, root, "quintstarter/README.md")
	for _, command := range out.Commands {
		if !strings.Contains(readme, "\n"+command+"\n") {
			t.Errorf("the starter's README lacks %q", command)
		}
	}
	if len(out.Commands) < 3 || strings.Contains(readme, starterGet) {
		t.Errorf("the README does not link this version: %q", out.Commands)
	}
	if readModuleFile(t, root, "go.mod") != mod {
		t.Fatal("modified module dependencies")
	}
	moduleJSON(t, "", "plan")
}

func TestLinkLibrary(t *testing.T) {
	const pseudo = "v0.2.1-0.20261226040527-bc59d9ff7aa0"
	for _, test := range []struct{ version, sum, get string }{
		{"v0.2.0", "", "v0.2.0"},
		{"v0.2.0", "h1:x", "v0.2.0"},
		{"v0.3.0-rc.1", "", "v0.3.0-rc.1"},
		{pseudo, "h1:x", pseudo}, // go install at a branch
		{pseudo, "", ""},
		{"v0.2.0+dirty", "", ""},
		{"(devel)", "", ""},
		{"", "", ""},
	} {
		note, command := linkLibrary(&debug.BuildInfo{Main: debug.Module{Version: test.version, Sum: test.sum}}, true)
		want := "go get github.com/nickethier/vergo@" + test.get
		if test.get == "" {
			want = `go mod edit -replace=github.com/nickethier/vergo="$VERGO_SRC"`
		}
		if command != want || (note == "") != (test.get != "") {
			t.Errorf("%+v: %q %q", test, note, command)
		}
	}
	if _, command := linkLibrary(nil, false); !strings.Contains(command, "-replace") {
		t.Error(command)
	}
}

func TestInitQuintRefusesCollisions(t *testing.T) {
	for _, name := range []string{"vergo.yaml", "quintstarter", "symlink"} {
		t.Run(name, func(t *testing.T) {
			root := newMultiEngineModule(t)
			other := "vergo.yaml"
			path := "quintstarter/request.go"
			switch name {
			case "symlink":
				if err := os.Symlink(t.TempDir(), "quintstarter"); err != nil {
					t.Skip(err)
				}
			case "vergo.yaml":
				path, other = "vergo.yaml", "quintstarter"
			}
			writeModuleFile(t, root, path, "existing")
			moduleJSON(t, "already_initialized", "init-quint")
			if _, err := os.Stat(other); !errors.Is(err, os.ErrNotExist) || readModuleFile(t, root, path) != "existing" {
				t.Fatalf("modified module on conflict: %v", err)
			}
		})
	}
}

func TestInitQuintWalkthrough(t *testing.T) {
	requireQuint(t)
	root := newMultiEngineModule(t)
	moduleJSON(t, "", "init-quint")
	first := checkReport(t, moduleJSON(t, "verification_failed", "verify"))
	if first.Passed != 1 || findCheck(t, first, "deadline-go").Status != "conformance_failed" {
		t.Fatal(first)
	}
	const mismatch = "pending   model false   code true"
	if _, msg, err := dispatchModule("explain", []string{"deadline-go"}, nil); err != nil || !strings.Contains(msg, mismatch) {
		t.Fatal(msg, err)
	}
	cases, err := filepath.Glob(".vergo/failures/mbt-*.itf.json")
	if err != nil || len(cases) != 1 {
		t.Fatal(cases, err)
	}
	replay := []string{"-target", "deadline-go", cases[0]}
	if _, msg, err := dispatchModule("replay", replay, nil); !errors.Is(err, errDivergence) || !strings.Contains(msg, mismatch) {
		t.Fatal(msg, err)
	}

	const path = "quintstarter/request.go"
	writeModuleFile(t, root, path, strings.Replace(readModuleFile(t, root, path), "r.Polls > 2", "r.Polls >= 2", 1))
	moduleJSON(t, "", "replay", replay[0], replay[1], replay[2])
	moduleJSON(t, "", "regress", "add", "-target", "deadline-go", "-expect", "itf", cases[0])
	moduleJSON(t, "", "regress", "check", "-target", "deadline-go")
	for _, cmd := range []string{"verify", "status"} {
		if r := checkReport(t, moduleJSON(t, "", cmd)); r.Passed != 2 {
			t.Fatalf("%s: %+v", cmd, r)
		}
	}

	// A new version of the model needs its saved steps computed again.
	saved := func() []string {
		t.Helper()
		files, err := filepath.Glob("quintstarter/regressions/case-*.itf.json")
		if err != nil || len(files) == 0 {
			t.Fatal(files, err)
		}
		return files
	}
	before := saved()
	const model = "quintstarter/deadline.qnt"
	text := readModuleFile(t, root, model)
	update := []string{"update", "-target", "deadline-go"}
	writeModuleFile(t, root, model, "// Another version.\n"+text)
	if _, msg, err := verifyModule(root, nil, false, nil); err == nil || !strings.Contains(msg, "vergo regress update -target deadline-go -test") {
		t.Fatal(msg, err)
	}
	fixed := readModuleFile(t, root, path)
	writeModuleFile(t, root, path, strings.Replace(fixed, "r.Polls >= 2", "r.Polls > 2", 1))
	if _, _, err := dispatchModule("regress", update, nil); !errors.Is(err, errDivergence) {
		t.Fatalf("kept steps that the code fails: %v", err)
	}
	writeModuleFile(t, root, path, fixed)
	writeModuleFile(t, root, model, strings.Replace(text, "not(pending), pending' = true", "pending, pending' = true", 1))
	if _, _, err := dispatchModule("regress", update, nil); err == nil || !strings.Contains(err.Error(), "no longer allows these steps") {
		t.Fatal(err)
	}
	if after := saved(); !slices.Equal(after, before) {
		t.Fatalf("a refused update changed %v to %v", before, after)
	}
	writeModuleFile(t, root, model, "// Another version.\n"+text)
	moduleJSON(t, "", append([]string{"regress"}, update...)...)
	moduleJSON(t, "", "regress", "check", "-target", "deadline-go")
}
