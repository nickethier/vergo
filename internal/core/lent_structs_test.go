package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const lentFixture = "../../testdata/conformance/m83_lent"

// A function can lend its struct to another function, also through an interface.
func TestLentStructs(t *testing.T) {
	checkObservations(t, lentFixture, "TestNativeLent", "lent", map[string]observed{
		"Payload": {"text", []string{"word", "bool"}, 7},
		"Ends":    {"text", []string{"word"}, 7},
		"Number":  {"text", []string{"word", "bool"}, 7},
		"Own":     {"text", []string{"word", "bool"}, 7},
		"Read":    {"text", []string{"header", "bool"}, 7},
		"Empty":   {"text", []string{"bool"}, 7},
		"Again":   {"text", []string{"word", "int"}, 7},
		"Odd":     {"text", []string{"word"}, 7},
		"Checked": {"text", []string{"word"}, 7},
		"Drain":   {"cursor", []string{"word", "cursor"}, 28},
	}, func(kind string, cells []uint64) (core.Value, string) {
		n := len(cells) - 1
		first, second := "word", "word"
		if kind == "cursor" {
			first, second = "list", "int"
		}
		return core.Value{Fields: []core.Value{coreWord(first, cells[:n]), coreWord(second, cells[n:])}},
			fmt.Sprintf("⟨%s,%s⟩", leanWord(first, cells[:n]), leanWord(second, cells[n:]))
	})
}

func TestLentStructUses(t *testing.T) {
	for name, want := range map[string]string{
		"Shared":    "unsupported local storage or address use",
		"Second":    "unsupported local storage or address use",
		"Kept":      "unsupported receiver use: last = c",
		"Unordered": "Go does not order a field read",
		"Mixed":     "method call on an interface that can hold values of unknown types: r.ReadByte()",
		"Open":      "method call on an interface that can hold values of unknown types: r.ReadByte()",
	} {
		if _, err := core.Load(lentFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// Number must not leave its reader behind for the next function.
	for _, name := range []string{"Number", "Own", "Number"} {
		if _, err := core.Load(lentFixture, ".", name); err != nil {
			t.Error(err)
		}
	}
}

// Asserted takes the pointer out of an interface. Only the model of interfaces
// as values describes that.
func TestLentStructAsserted(t *testing.T) {
	p, err := core.Load(lentFixture, ".", "Asserted")
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range p.Records {
		if r.Variant {
			return
		}
	}
	t.Error("the model has no interface record")
}
