// Package gotarget gives each Go build its own target environment.
package gotarget

import (
	"os"
	"slices"
	"strings"
)

// Platform is a validated GOOS/GOARCH pair from a manifest or the host.
// Its zero value inherits the caller's build settings.
type Platform string

// Environ returns a private environment suitable for both go/packages
// and exec.Cmd. Neither consumer has to resolve duplicate target keys.
func (p Platform) Environ() []string {
	env := os.Environ()
	if p == "" {
		return env
	}
	goos, arch, _ := strings.Cut(string(p), "/")
	env = slices.DeleteFunc(env, func(kv string) bool {
		key, _, _ := strings.Cut(kv, "=")
		return strings.EqualFold(key, "GOOS") || strings.EqualFold(key, "GOARCH")
	})
	return append(env, "GOOS="+goos, "GOARCH="+arch)
}
