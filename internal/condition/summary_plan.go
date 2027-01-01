package condition

import (
	"context"
	"fmt"
	"reflect"

	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// SummaryPlan is an experimental calculus. An entry using fresh-result
// hypotheses is meaningful only with all its bridges and prerequisites.
type SummaryPlan struct {
	Domains      []DomainReport
	Version      int
	Inventory    mc.Inventory
	Declarations mc.Registry
	Sources      []Source
	Entries      []logic.Located
	Bridges      []mc.Bridge
}

func (p *SummaryPlan) Validate(ctx context.Context, dir string, sel mc.Selection) error {
	q, err := Summaries(ctx, dir, sel)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(p, q) {
		return fmt.Errorf("summary plan differs from selected source")
	}
	return nil
}
