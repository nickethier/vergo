// Package home names the directory where Vergo keeps the tools it installs.
//
// This package is not for use by other modules. It is here because both the
// vergo command and the library for model tests need it, and any release can
// change it without notice.
package home

import (
	"errors"
	"os"
	"path/filepath"
)

// Dir is $VERGO_HOME, or .vergo in the user's home directory.
func Dir() (string, error) {
	if home := os.Getenv("VERGO_HOME"); home != "" {
		if !filepath.IsAbs(home) {
			return "", errors.New("VERGO_HOME must be an absolute path")
		}
		return filepath.Clean(home), nil
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(home, ".vergo"), nil
}
