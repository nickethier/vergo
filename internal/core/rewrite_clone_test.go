package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

func TestRewriteClonedField(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, name := range []string{"GenericSet", "Explicit", "StillNil", "Direct", "Named", "Scalar", "Copied"} {
		if _, err := core.Load("../hunt/testdata/clonedfields", ".", name); err != nil {
			t.Errorf("%s: %v", name, err)
		}
	}
	for _, name := range []string{"Shared", "Divide", "WriteAfter", "OtherKey", "CrossRead", "CaptureField", "AliasOfClone", "ReplaceDuringRange", "SharedSlice", "NilWrite"} {
		if _, err := core.Load("../hunt/testdata/clonedfields", ".", name); err == nil || strings.Contains(err.Error(), "crashed") {
			t.Errorf("%s: expected a clean refusal, got %v", name, err)
		}
	}
}
