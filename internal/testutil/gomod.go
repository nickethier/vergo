package testutil

// MinGoVersion is the oldest Go major release Vergo supports (N-1).
const MinGoVersion = "1.26"

// GoMod returns a minimal go.mod file targeting MinGoVersion.
func GoMod(module string) string {
	return "module " + module + "\n\ngo " + MinGoVersion + "\n"
}
