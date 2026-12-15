// Package selector parses package function names and optional Go type arguments.
package selector

import (
	"go/token"
	"strings"
)

func ident(s string) bool { return token.IsIdentifier(s) && s != "_" }

// Parse accepts identifiers, slices and maps of identifiers. Names resolve in
// the selected package's scope, including predeclared types.
func Parse(s string) (string, []string, bool) {
	name, list, found := strings.Cut(s, "[")
	if !found || !ident(name) {
		return name, nil, !found && ident(name)
	}
	if !strings.HasSuffix(list, "]") {
		return "", nil, false
	}
	args := strings.Split(strings.TrimSuffix(list, "]"), ",")
	for i, a := range args {
		a = strings.TrimSpace(a)
		args[i] = a
		if key, val, ok := strings.Cut(strings.TrimPrefix(a, "map["), "]"); strings.HasPrefix(a, "map[") && ok && ident(key) && ident(val) {
			continue
		}
		if !ident(strings.TrimPrefix(a, "[]")) {
			return "", nil, false
		}
	}
	return name, args, true
}
