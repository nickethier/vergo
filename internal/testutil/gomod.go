package testutil

import "os"

// MinGoVersion is the oldest Go major release Vergo supports (N-1).
const MinGoVersion = "1.26"

// GoMod returns a minimal go.mod file targeting MinGoVersion.
func GoMod(module string) string {
	return "module " + module + "\n\ngo " + MinGoVersion + "\n"
}

// IgnoreWorkspace lets the tests of a package use the modules in testdata. The
// go.work of this repository leaves them out, so the go command refuses them.
func IgnoreWorkspace() { os.Setenv("GOWORK", "off") }
