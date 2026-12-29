package main

import (
	"fmt"
	"os"
	"path/filepath"
	"runtime/debug"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/module"
	"golang.org/x/mod/semver"
)

const (
	// commandModule contained the library too, up to v0.4.1.
	commandModule = "github.com/nickethier/vergo"
	// library is the module with the packages that a model test imports. It has
	// its own go.mod, so that a user's module needs few dependencies.
	library = commandModule + "/pkg"
)

// goMod reads the go.mod in root. It returns an empty one if it cannot, because
// callers only choose a hint with it.
func goMod(root string) *modfile.File {
	data, err := os.ReadFile(filepath.Join(root, "go.mod"))
	if err != nil {
		return &modfile.File{}
	}
	mod, err := modfile.Parse("go.mod", data, nil)
	if err != nil {
		return &modfile.File{}
	}
	return mod
}

// required returns the version of a module that mod requires, or "".
func required(mod *modfile.File, path string) string {
	for _, r := range mod.Require {
		if r.Mod.Path == path {
			return r.Mod.Version
		}
	}
	return ""
}

func requiresLibrary(root string) bool {
	mod := goMod(root)
	return mod.Module != nil && mod.Module.Mod.Path == library || required(mod, library) != ""
}

// releasedVersion returns the version of this binary if the Go command can
// download the library in the same version, and "" for another build.
func releasedVersion(info *debug.BuildInfo, ok bool) string {
	if !ok {
		return ""
	}
	// A local build of an untagged commit has a pseudo-version, but only go
	// install records a checksum.
	v := info.Main.Version
	if semver.IsValid(v) && semver.Build(v) == "" && (info.Main.Sum != "" || !module.IsPseudoVersion(v)) {
		return v
	}
	return ""
}

// linkLibrary returns the command that makes the module of mod use the library
// that matches this binary. Only a published version can be downloaded, so the
// command for another build comes with a note.
func linkLibrary(mod *modfile.File, info *debug.BuildInfo, ok bool) (note, command string) {
	v := releasedVersion(info, ok)
	// Before the library had its own module, go get added the module of the
	// command. Go refuses to choose between two modules with the same package.
	old := required(mod, commandModule)
	if v == "" {
		drop := ""
		if old != "" {
			drop = "-droprequire=" + commandModule + " "
		}
		return "# This is a development build of Vergo. Set VERGO_SRC to the absolute path of its checkout.",
			"go mod edit " + drop + "-replace=" + library + `="$VERGO_SRC/pkg"`
	}
	command = "go get "
	switch {
	case old == "":
	case slices.ContainsFunc(mod.Tool, func(t *modfile.Tool) bool { return strings.HasPrefix(t.Path, commandModule+"/") }):
		command += commandModule + "@" + v + " "
	default:
		command += commandModule + "@none "
	}
	return "", command + library + "@" + v
}

// libraryHint explains a test that failed for a reason that the version of the
// library in root's go.mod may cause. It returns "" if nothing points to that.
func libraryHint(root, output string, info *debug.BuildInfo, ok bool) string {
	mod := goMod(root)
	if strings.Contains(output, "ambiguous import") && strings.Contains(output, library+"/") {
		_, link := linkLibrary(mod, info, ok)
		return fmt.Sprintf("\n%s is a module of its own after v0.4.1, and your go.mod still requires an older %s. Run %s and then go mod tidy.", library, commandModule, link)
	}
	command, used := releasedVersion(info, ok), required(mod, library)
	replaced := slices.ContainsFunc(mod.Replace, func(r *modfile.Replace) bool { return r.Old.Path == library })
	if command == "" || used == "" || used == command || replaced {
		return ""
	}
	return fmt.Sprintf("\nThis is Vergo %s, but your go.mod requires %s %s. If that is the cause, use the same version for both: go get %s@%s", command, library, used, library, command)
}
