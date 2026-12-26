// Package cheap adds a type to an interface of the package sealed.
package cheap

import sealed "example.org/vergo/conformance/m96"

type Road struct{ sealed.Road }

func (Road) Toll() int64 { return 0 }

func Free() int64 { return sealed.ExportedField(Road{}) }
