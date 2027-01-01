package condition

import (
	"context"
	"fmt"
	"reflect"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// DomainReport is independent of proof status. Only a concrete successful
// assignment justifies Witnessed. Unknown never means empty.
type DomainReport struct {
	Target  mc.Target
	Status  mc.Domain
	Witness []uint64
}

// ModularPlan describes experimental work. It is not proof evidence.
// Entries retain every occurrence in dependency-first order.
type ModularPlan struct {
	Scope        mc.Selection
	Declarations mc.Registry
	Sources      []Source
	Domains      []DomainReport
	Roots        []mc.Root
	Entries      []logic.Located
}

// Validate regenerates the complete implementation plan using the caller's
// independent selection, including declarations, locations and dependencies.
func (p *ModularPlan) Validate(ctx context.Context, dir string, sel mc.Selection) error {
	current, err := Implementations(ctx, dir, sel)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(current, p) {
		return fmt.Errorf("modular implementation plan differs from current source")
	}
	return nil
}
