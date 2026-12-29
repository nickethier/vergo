package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/manifest"
)

// The proofs about Go's library run at night. This checks on every pull request
// that the nightly run will find them all, and that the page lists them.
func TestStdlibManifest(t *testing.T) {
	const root = "../../stdlib"
	f, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	page, err := os.ReadFile(filepath.Join(root, "README.md"))
	if err != nil {
		t.Fatal(err)
	}
	// TestTimeSource and TestRoundSource check these on every pull request.
	used := []string{"time/source.lean", "time/dates.lean", "math/round.lean"}
	for _, target := range f.Targets {
		used = append(used, target.Contract, target.Proof)
		for _, helper := range target.HelperProofs {
			_, path, named := strings.Cut(helper, "=")
			if !named {
				path = helper
			}
			used = append(used, path)
		}
		if !strings.Contains(string(page), "`"+target.Name+"`") {
			t.Errorf("stdlib/README.md does not list %s", target.Name)
		}
		if !strings.HasPrefix(target.Proof, strings.TrimPrefix(target.Package, "./")+"/") {
			t.Errorf("%s: %s is not in the directory of its package %s", target.Name, target.Proof, target.Package)
		}
	}
	err = filepath.WalkDir(root, func(path string, entry fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if entry.IsDir() && entry.Name() == ".vergo" {
			return filepath.SkipDir
		}
		name, _ := filepath.Rel(root, path)
		if ext := filepath.Ext(path); (ext == ".lean" || ext == ".proof") && !slices.Contains(used, filepath.ToSlash(name)) {
			t.Errorf("no target in stdlib/vergo.yaml uses %s", name)
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
}

func TestCheckPlatforms(t *testing.T) {
	file := &manifest.File{Platforms: []string{"linux/amd64"}}
	if got := checkPlatforms(file, manifest.Target{Engine: "lean"}); !slices.Equal(got, file.Platforms) {
		t.Errorf("platforms of the file: %v", got)
	}
	own := []string{"linux/arm", "linux/mips64le"}
	if got := checkPlatforms(file, manifest.Target{Engine: "lean", Platforms: own}); !slices.Equal(got, own) {
		t.Errorf("platforms of the target: %v", got)
	}
}
