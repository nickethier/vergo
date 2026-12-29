package core_test

import (
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const interfaceFields = "../hunt/testdata/schedules"

// The package schedules of internal/hunt/testdata compares the models with
// compiled Go. Vergo has to accept these functions, which call a method of an
// interface that a struct holds.
func TestInterfaceFields(t *testing.T) {
	t.Setenv("GOWORK", "off")
	for _, name := range []string{"A1", "A3", "A4", "A5", "A9", "A14", "A17", "A25", "A31", "A37", "B1", "B2", "C8", "C12", "C15", "C24", "C28"} {
		p, err := core.Load(interfaceFields, ".", name)
		if err != nil {
			t.Errorf("%s: %v", name, err)
			continue
		}
		// Every type that the interface can hold is listed, or the report says less.
		for id, r := range p.Records {
			if !strings.HasSuffix(id, ".plan") && !strings.HasSuffix(id, ".shape") {
				continue
			}
			holders := 0
			for _, held := range r.Types {
				if held.Field == 0 && (strings.HasSuffix(held.Type, ".job") || strings.HasSuffix(held.Type, ".sheet")) {
					holders++
				}
			}
			if !r.Variant || !r.Sealed || holders != 2 {
				t.Errorf("%s: %s has types %v", name, id, r.Types)
			}
		}
	}
}

// In these, another name for the struct behind the interface could show a write,
// a struct holds the interface that it has itself, or Go leaves the order open.
func TestInterfaceFieldRejections(t *testing.T) {
	const (
		later  = "store to a local variable after its address was used"
		holder = "interface method that a type gets from a field"
	)
	t.Setenv("GOWORK", "off")
	for name, want := range map[string]string{
		"A6": later, "A7": later, "A12": later, "A20": later, "C27": later,
		"A8": "c.n = c.n + 1", "A10": holder, "A11": holder,
		"A22": "", "A23": "", "A24": "", "A34": "", "C4": "", "C5": "", "C6": "", "C10": "", "C26": "",
	} {
		if _, err := core.Load(interfaceFields, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}
