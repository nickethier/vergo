package core

import (
	"fmt"
	"go/token"
	"strings"
)

// The SSA pass checks aliasing and non-escape before erasing addresses.
// Validate the invariants still observable in a serialized snapshot.
func validateReceiverBoundary(p *Program) error {
	if p.Step != nil || p.Writable || p.Recursive || len(p.Inputs) != 1 || len(p.Results) != 1 || p.Results[0] != "bool" && !number(p.Results[0]) {
		return fmt.Errorf("expected an acyclic read-only method with a single scalar result")
	}
	record, ok := p.Records[p.Inputs[0]]
	name, method, found := strings.Cut(p.Function, ".")
	if !ok || !found || record.Name != name || !token.IsIdentifier(method) || p.Package == "" || p.Inputs[0] != "record:"+p.Package+"."+name {
		return fmt.Errorf("invalid read-only receiver identity")
	}
	for _, field := range record.Fields {
		if field.Type != "bool" && !number(field.Type) {
			return fmt.Errorf("read-only receiver requires flat scalar fields")
		}
	}
	return nil
}
