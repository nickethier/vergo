package modstate

import (
	"fmt"
	"reflect"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/induction"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// LoopCheck records the reviewed induction rule and every remaining
// range condition. The schema excludes hidden calls, writes and unmodeled
// control flow. A successful match does not audit the Lean theorem.
type LoopCheck struct {
	StateCheck
	Derivation induction.Plan
}

// BindLoop checks the actual rule and helper graph against a fixed native
// induction schema. The caller must audit both the bound theorem and all
// returned obligations. No caller or storage proof can be inferred here.
func BindLoop(p *core.Program, theorem []byte) (LoopCheck, error) {
	plan, err := induction.Generate(p)
	if err != nil {
		return LoopCheck{}, err
	}
	obligations, err := induction.Check(p, plan)
	if err != nil {
		return LoopCheck{}, err
	}
	if err := induction.BindTheorem(plan.Invariant, theorem); err != nil {
		return LoopCheck{}, err
	}
	helper := p.Callees[0]
	return LoopCheck{StateCheck: StateCheck{Version: StateVersion, Source: plan.Source, Target: mc.Target{Package: helper.Package, Name: helper.Function}, Required: obligations}, Derivation: plan}, nil
}

func (c LoopCheck) Validate(p *core.Program, theorem []byte) error {
	current, err := BindLoop(p, theorem)
	if err != nil {
		return err
	}
	if !reflect.DeepEqual(c, current) {
		return fmt.Errorf("loop binding differs from reviewed induction plan")
	}
	return nil
}
