package sealed_test

import (
	"testing"

	sealed "example.org/vergo/conformance/m96"
)

type half struct{ sealed.Plan }

func (h half) Price() int64 { return h.Cents / 2 }

type free struct{ sealed.Fee }

func (free) Amount() int64 { return 0 }

type low struct{ sealed.Tax1 }

func (low) Tax() int64 { return 0 }

type side struct{ sealed.Road }

func (side) Toll() int64 { return 0 }

// Another package can add a type to an interface with an unexported method.
func TestForeign(t *testing.T) {
	if sealed.ExportedType(half{sealed.Plan{Cents: 10}}) != 5 || sealed.ExportedInterface(free{}) != 0 || sealed.ExportedAlias(low{}) != 0 || sealed.ExportedField(side{}) != 0 {
		t.Fatal("the method of the foreign type did not run")
	}
}
