package modaudit

import (
	"os"
	"testing"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/modstate"
)

func TestLocalObligations(t *testing.T) {
	sel := mc.Selection{Patterns: []string{"../modstate/testdata/local"}}
	src, err := mc.Load(t.Context(), ".", sel)
	if err != nil {
		t.Fatal(err)
	}
	target := mc.Target{Package: "github.com/nickethier/vergo/internal/modstate/testdata/local", Name: "ScanCalls"}
	check, err := modstate.Local(src, target)
	if err != nil {
		t.Fatal(err)
	}
	if os.Getenv("VERGO_L3") != "" {
		if err := AuditLocal(t.Context(), ".", sel, target, check); err != nil {
			t.Fatal(err)
		}
	}
	check.Required = check.Required[1:]
	if err := AuditLocal(t.Context(), ".", sel, target, check); err == nil {
		t.Fatal("accepted missing range obligation")
	}
}
