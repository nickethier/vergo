package main

import (
	"errors"
	"fmt"
	"go/version"
	"os/exec"
	"runtime"
	"strings"
)

// staleBuildAdvice explains how to rebuild Vergo when it was built with an
// older Go release than the one it runs against. Vergo type-checks the
// standard library of the active toolchain with the go/types it was built
// with, so newer sources can fail to load. It returns "" when the build is
// recent enough or either version is unknown.
func staleBuildAdvice(built, active string) string {
	// Versions can carry a suffix, as in "go1.27.5 X:nocoverageredesign".
	built, _, _ = strings.Cut(built, " ")
	active, _, _ = strings.Cut(active, " ")
	if !version.IsValid(built) || !version.IsValid(active) || version.Compare(version.Lang(built), version.Lang(active)) >= 0 {
		return ""
	}
	return fmt.Sprintf("This vergo was built with %s but the active Go is %s, so some packages may fail to load. Rebuild it with GOTOOLCHAIN=%s go install github.com/nickethier/vergo/cmd/vergo@latest", built, active, active)
}

// explainLoadFailure adds rebuild advice to a package loading error. Other
// errors, and load errors from a current build, are returned unchanged.
func explainLoadFailure(err error) error {
	var failure *moduleFailure
	if !errors.As(err, &failure) || failure.Code != "package_load_error" {
		return err
	}
	out, e := exec.Command("go", "env", "GOVERSION").Output()
	if e != nil {
		return err
	}
	advice := staleBuildAdvice(runtime.Version(), strings.TrimSpace(string(out)))
	if advice == "" {
		return err
	}
	return moduleError(failure.Code, fmt.Errorf("%s\n%s", failure.Message, advice))
}
