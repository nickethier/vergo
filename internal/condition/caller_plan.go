package condition

import (
	"context"
	"fmt"
	"reflect"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// CallerPlan retains every selected call separately, even when identical
// logical claims are shared. No implementation evidence is inferred.
type CallerPlan struct {
	Inventory    mc.Inventory
	Declarations mc.Registry
	Sources      []Source
	Occurrences  []mc.Occurrence
	Roots        []mc.Root
	Entries      []logic.Located
}

func (p *CallerPlan) Validate(ctx context.Context, dir string, sel mc.Selection) error {
	current, err := Callers(ctx, dir, sel)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(current, p) {
		return fmt.Errorf("caller plan differs from current source")
	}
	return nil
}
