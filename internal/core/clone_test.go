package core_test

import (
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestMapsCloneBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			runNativeFixture(t, "../../testdata/clone", "TestNativeClone")
			for fn, want := range map[string]string{
				"Clone[map[bool]uint64,bool,uint64]": "maps.Clone: unsupported map result map[bool]uint64",
				"clone":                              "maps.clone: missing SSA body",
			} {
				p, err := core.Load(".", "maps", fn)
				if p != nil || err == nil || err.Error() != want {
					t.Errorf("maps.%s: got program %v, error %v, want %q", fn, p != nil, err, want)
				}
			}
		})
	}
}
