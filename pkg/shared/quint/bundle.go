package quint

import (
	"errors"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"

	"github.com/nickethier/vergo/pkg/shared/home"
)

const (
	// BundledVersion is the Quint release that vergo setup installs.
	BundledVersion = "0.35.0"
	// EvaluatorVersion is the evaluator that BundledVersion runs simulations with.
	EvaluatorVersion = "0.8.0"
)

// Bundled is where vergo setup installs Quint. The directory also holds a
// QUINT_HOME of its own, so the user's ~/.quint is neither used nor changed.
func Bundled() (string, error) {
	root, err := home.Dir()
	if err != nil {
		return "", err
	}
	return filepath.Join(root, "quint-"+BundledVersion), nil
}

// BundledRunner runs the Quint in dir, which has the layout of Bundled.
func BundledRunner(dir string) *Runner {
	return &Runner{Bin: filepath.Join(dir, "bin", "quint"), Home: filepath.Join(dir, "home")}
}

// Evaluator is where the Quint in dir looks for its evaluator.
func Evaluator(dir string) string {
	return filepath.Join(dir, "home", "rust-evaluator-v"+EvaluatorVersion, "quint_evaluator")
}

// findBundled returns exec.ErrNotFound if vergo setup has not installed Quint.
func findBundled() (string, error) {
	dir, err := Bundled()
	if err != nil {
		return "", exec.ErrNotFound
	}
	if _, err := os.Lstat(dir); errors.Is(err, fs.ErrNotExist) {
		return "", exec.ErrNotFound
	}
	return exec.LookPath(BundledRunner(dir).Bin)
}

// ExportBundled lets child processes use Vergo's own Quint if Resolve would.
// A module's tests may link an older Vergo library that looks only on PATH.
func ExportBundled() error {
	if os.Getenv("VERGO_QUINT_BIN") != "" {
		return nil
	}
	if _, err := exec.LookPath("quint"); !errors.Is(err, exec.ErrNotFound) {
		return nil
	}
	bin, err := findBundled()
	if err != nil {
		return nil // Resolve reports it to the commands that need Quint.
	}
	return errors.Join(
		os.Setenv("VERGO_QUINT_BIN", bin),
		os.Setenv("QUINT_HOME", filepath.Join(filepath.Dir(filepath.Dir(bin)), "home")),
	)
}
