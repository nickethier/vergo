package conform

import (
	"context"
	"fmt"
)

// Admission evaluates a standalone Lean predicate on ordered input leaves.
// Source is trusted Lean code compiled without the translated implementation.
func Admission(ctx context.Context, src string, cases []Case) ([]bool, error) {
	return leanPredicate(ctx, src, "admit xs", cases)
}

// The predicate expression is generated internally. Values enter only through
// the batch protocol, which validates IDs, response count and Boolean text.
func leanPredicate(ctx context.Context, src, expression string, cases []Case) ([]bool, error) {
	plan := Plan{Results: []Field{{Path: "predicate", Type: "bool", Bits: 1}}}
	driver := "import Model\nimport Lean.Data.Json\n\ndef observeCase (xs : List String) : Option (List String) :=\n  some [\"returned\", toString ((" + expression + ") : Bool)]\n" + leanBatchMain
	rows, err := executeLean(ctx, plan, src, driver, cases)
	if err != nil {
		return nil, err
	}
	ok := make([]bool, len(rows))
	for i, o := range rows {
		if len(o.Results) != 1 {
			return nil, fmt.Errorf("missing predicate result for %q", o.ID)
		}
		ok[i] = o.Results[0] == "true"
	}
	return ok, nil
}
