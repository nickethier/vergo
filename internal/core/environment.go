package core

import "golang.org/x/tools/go/ssa"

// environmentCall returns the name for reports if f reads an environment
// variable. The answer is that of unknown code: any string, and for
// os.LookupEnv any Boolean with it. Two reads can give different answers, also
// for the same name, because other code can change the variable in between. The
// model does not say that the string is empty if the variable is missing.
func environmentCall(f *ssa.Function) string {
	if f == nil || f.Pkg == nil || f.Pkg.Pkg.Path() != "os" || f.Signature.Recv() != nil {
		return ""
	}
	switch f.Name() {
	case "Getenv", "LookupEnv":
		return "os." + f.Name()
	}
	return ""
}
