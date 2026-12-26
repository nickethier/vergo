package main

import (
	"bytes"
	"embed"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime/debug"
	"strings"

	"golang.org/x/mod/module"
	"golang.org/x/mod/semver"

	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/quint"
)

//go:embed init_quint/*
var quintStarter embed.FS

func initQuintModule(root string, args []string) (any, string, error) {
	if len(args) != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["init-quint"]))
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer dir.Close()
	// Never merge generated code into an existing package. Check both names
	// before writing and still require exclusive creation on every write.
	const pkg = "quintstarter"
	for _, name := range []string{manifest.Filename, pkg} {
		if _, err := dir.Lstat(name); err == nil {
			return nil, "", moduleError("already_initialized", fmt.Errorf("%s exists; run init-quint in a fresh Go module", name))
		} else if !errors.Is(err, os.ErrNotExist) {
			return nil, "", err
		}
	}
	if err := dir.Mkdir(pkg, 0755); err != nil {
		return nil, "", err
	}
	if err := dir.Mkdir(filepath.Join(pkg, "regressions"), 0755); err != nil {
		return nil, "", err
	}
	note, link := linkLibrary(debug.ReadBuildInfo())
	var files []string
	for _, name := range []string{"deadline.qnt", "request.go.txt", "request_test.go.txt", "README.md", "regressions/README.md", manifest.Filename} {
		data, err := quintStarter.ReadFile("init_quint/" + name)
		if err != nil {
			return nil, "", err
		}
		if name == "README.md" {
			data = bytes.Replace(data, []byte(starterGet), []byte(strings.TrimPrefix(note+"\n", "\n")+link), 1)
		}
		path := name
		if name != manifest.Filename {
			path = pkg + "/" + strings.TrimSuffix(name, ".txt")
		}
		f, err := dir.OpenFile(filepath.FromSlash(path), os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
		if err != nil {
			return nil, "", err
		}
		_, err = f.Write(data)
		if err = errors.Join(err, f.Close()); err != nil {
			return nil, "", err
		}
		files = append(files, path)
	}
	commands := []string{link, "go mod tidy", "vergo verify"}
	if _, err := quint.Resolve(); errors.Is(err, exec.ErrNotFound) {
		commands = append([]string{"vergo setup -quint -lean=false -guide=false"}, commands...)
	}
	const next = "The check named deadline-go fails on purpose. quintstarter/README.md shows how to find and fix the bug."
	human := "Created vergo.yaml and quintstarter/. "
	if note != "" {
		human += strings.TrimPrefix(note, "# ") + " "
	}
	human += "Next, run:\n\n  " + strings.Join(commands, "\n  ") + "\n\n" + next
	return map[string]any{"files": files, "commands": commands, "next": next}, human, nil
}

const library = "github.com/nickethier/vergo"

// starterGet is the line of the starter's README that linkLibrary replaces.
const starterGet = "go get " + library + "@latest"

// linkLibrary returns the command that makes a module use the library version
// that matches this binary. Only a published version can be downloaded, so the
// command for another build comes with a note.
func linkLibrary(info *debug.BuildInfo, ok bool) (note, command string) {
	if ok {
		// A local build of an untagged commit has a pseudo-version, but only go
		// install records a checksum.
		v := info.Main.Version
		if semver.IsValid(v) && semver.Build(v) == "" && (info.Main.Sum != "" || !module.IsPseudoVersion(v)) {
			return "", "go get " + library + "@" + v
		}
	}
	return "# This is a development build of Vergo. Set VERGO_SRC to the absolute path of its checkout.",
		"go mod edit -replace=" + library + `="$VERGO_SRC"`
}
