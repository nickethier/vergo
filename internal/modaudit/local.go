package modaudit

import (
	"context"
	"fmt"
	"reflect"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/modstate"
)

// AuditLocal checks one supported range model. It never assumes the body
// marker on the first iteration or on the empty range. Independent
// regeneration binds the complete model, including continuing edges.
func AuditLocal(ctx context.Context, dir string, sel mc.Selection, target mc.Target, proposed modstate.StateCheck) error {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return err
	}
	current, err := modstate.Local(src, target)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(current, proposed) {
		return fmt.Errorf("stale range obligations")
	}
	return auditEntries(ctx, current.Required)
}
