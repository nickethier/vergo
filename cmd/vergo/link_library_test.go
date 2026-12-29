package main

import (
	"runtime/debug"
	"strings"
	"testing"

	"golang.org/x/mod/modfile"
)

func TestLinkLibrary(t *testing.T) {
	const pseudo = "v0.2.1-0.20261226040527-bc59d9ff7aa0"
	for _, test := range []struct{ version, sum, get string }{
		{"v0.5.0", "", "v0.5.0"},
		{"v0.5.0", "h1:x", "v0.5.0"},
		{"v0.5.0-rc.1", "", "v0.5.0-rc.1"},
		{pseudo, "h1:x", pseudo}, // go install at a branch
		{pseudo, "", ""},
		{"v0.5.0+dirty", "", ""},
		{"(devel)", "", ""},
		{"", "", ""},
	} {
		note, command := linkLibrary(&modfile.File{}, &debug.BuildInfo{Main: debug.Module{Version: test.version, Sum: test.sum}}, true)
		want := "go get github.com/nickethier/vergo/pkg@" + test.get
		if test.get == "" {
			want = `go mod edit -replace=github.com/nickethier/vergo/pkg="$VERGO_SRC/pkg"`
		}
		if command != want || (note == "") != (test.get != "") {
			t.Errorf("%+v: %q %q", test, note, command)
		}
	}
	if _, command := linkLibrary(&modfile.File{}, nil, false); !strings.Contains(command, "-replace") {
		t.Error(command)
	}
}

// Up to v0.4.1, the library was in the module of the command.
func TestLinkLibraryFromOldModule(t *testing.T) {
	const old = "module example.org/shop\n\ngo 1.26.0\n\nrequire github.com/nickethier/vergo v0.4.1\n"
	info := &debug.BuildInfo{Main: debug.Module{Version: "v0.5.0"}}
	for _, test := range []struct {
		mod, want string
		info      *debug.BuildInfo
	}{
		{old, "go get github.com/nickethier/vergo@none github.com/nickethier/vergo/pkg@v0.5.0", info},
		{old + "\ntool github.com/nickethier/vergo/cmd/vergo\n", "go get github.com/nickethier/vergo@v0.5.0 github.com/nickethier/vergo/pkg@v0.5.0", info},
		{old, `go mod edit -droprequire=github.com/nickethier/vergo -replace=github.com/nickethier/vergo/pkg="$VERGO_SRC/pkg"`, &debug.BuildInfo{}},
	} {
		root := t.TempDir()
		writeModuleFile(t, root, "go.mod", test.mod)
		if requiresLibrary(root) {
			t.Error("the old module counts as the library")
		}
		if _, command := linkLibrary(goMod(root), test.info, true); command != test.want {
			t.Errorf("got %q, want %q", command, test.want)
		}
	}
}

func TestLibraryHint(t *testing.T) {
	info := &debug.BuildInfo{Main: debug.Module{Version: "v0.5.1"}}
	for _, test := range []struct{ name, mod, output, want string }{
		{"same", "require github.com/nickethier/vergo/pkg v0.5.1", "", ""},
		{"none", "", "", ""},
		{"other", "require github.com/nickethier/vergo/pkg v0.5.0", "", "go get github.com/nickethier/vergo/pkg@v0.5.1"},
		{"replaced", "require github.com/nickethier/vergo/pkg v0.5.0\nreplace github.com/nickethier/vergo/pkg => ../pkg", "", ""},
		{"ambiguous", "require (\ngithub.com/nickethier/vergo v0.4.1\ngithub.com/nickethier/vergo/pkg v0.5.1\n)",
			"ambiguous import: found package github.com/nickethier/vergo/pkg/mbt in multiple modules", "Run go get github.com/nickethier/vergo@none github.com/nickethier/vergo/pkg@v0.5.1 and then go mod tidy."},
	} {
		t.Run(test.name, func(t *testing.T) {
			root := t.TempDir()
			writeModuleFile(t, root, "go.mod", "module example.org/shop\n\ngo 1.26.0\n\n"+test.mod+"\n")
			got := libraryHint(root, test.output, info, true)
			if (got == "") != (test.want == "") || !strings.Contains(got, test.want) {
				t.Errorf("got %q, want %q", got, test.want)
			}
		})
	}
}
