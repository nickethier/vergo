package testutil

import (
	"os"
	"testing"

	"golang.org/x/mod/modfile"
	"golang.org/x/mod/semver"
)

// A release raises the version of the library in both files. If they differ, a
// build looks for a version that has no tag yet.
func TestLibraryVersion(t *testing.T) {
	const library = "github.com/nickethier/vergo/pkg"
	read := func(name string) []byte {
		t.Helper()
		data, err := os.ReadFile("../../" + name)
		if err != nil {
			t.Fatal(err)
		}
		return data
	}
	mod, err := modfile.Parse("go.mod", read("go.mod"), nil)
	if err != nil {
		t.Fatal(err)
	}
	work, err := modfile.ParseWork("go.work", read("go.work"), nil)
	if err != nil {
		t.Fatal(err)
	}
	required, replaced := "", ""
	for _, r := range mod.Require {
		if r.Mod.Path == library {
			required = r.Mod.Version
		}
	}
	for _, r := range work.Replace {
		if r.Old.Path == library {
			replaced = r.Old.Version
		}
	}
	if !semver.IsValid(required) || required != replaced {
		t.Errorf("go.mod requires version %q of the library, and go.work has %q", required, replaced)
	}
	// go install refuses a go.mod with a replacement.
	if len(mod.Replace) != 0 {
		t.Error("go.mod has a replace directive")
	}
}
