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
	return validateSnapshotFields(p, p.Inputs[0])
}

// inspectRecords has already checked cycles, expanded size and depth.
func validateSnapshotFields(p *Program, id string) error {
	seen := map[string]bool{}
	var visit func(string) error
	visit = func(key string) error {
		if seen[key] {
			return nil
		}
		seen[key] = true
		r, ok := p.Records[key]
		if !ok || r.Name == "" || !strings.HasSuffix(key, "."+r.Name) {
			return fmt.Errorf("receiver requires named records with scalar leaves, got %q", key)
		}
		for _, f := range r.Fields {
			if f.Type == "bool" || number(f.Type) {
				continue
			}
			if err := visit(f.Type); err != nil {
				return fmt.Errorf("receiver field %s: %w", f.Name, err)
			}
		}
		return nil
	}
	return visit(id)
}
