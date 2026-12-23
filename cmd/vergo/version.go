package main

import (
	"errors"
	"fmt"
	"runtime"
	"runtime/debug"
)

// verifierVersion reports the module version stamped by the Go command. Tagged
// builds and go install @version both carry the tag, so no linker flags are used.
func verifierVersion() string {
	if info, ok := debug.ReadBuildInfo(); ok && info.Main.Version != "" {
		return info.Main.Version
	}
	return "(devel)"
}

// versionModule needs no Go module. The Go version matters because a binary
// may fail to load source for a Go release newer than its own.
func versionModule(args []string) (any, string, error) {
	if len(args) != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["version"]))
	}
	info := map[string]string{
		"version": verifierVersion(), "go_version": runtime.Version(),
		"goos": runtime.GOOS, "goarch": runtime.GOARCH,
	}
	return info, fmt.Sprintf("vergo %s (built with %s for %s/%s)", info["version"], info["go_version"], info["goos"], info["goarch"]), nil
}
