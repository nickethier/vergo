package induction

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	"github.com/nickethier/vergo/internal/structured"
)

type Invariant string

const (
	SumSuffix  Invariant = "accumulator + sum(unread) = sum(original) mod 2^64"
	Membership Invariant = "member(needle, unread) iff member(needle, original)"
)

var ErrInvalid = errors.New("invalid range derivation")

// The length slot is fixed at entry. At the header, the next read is at
// Counter+1. A continuing step advances that counter by exactly one.
type Variant struct{ Length, Counter int }

type Plan struct {
	Source    [32]byte
	Invariant Invariant
	Remaining Variant
	Steps     []Phase
	Required  []logic.ID
}

// Generate selects a reviewed induction rule. Its output is a proposal
// and must be checked against the independently retained semantic program.
func Generate(p *core.Program) (Plan, error) {
	source, err := validated(p)
	if err != nil {
		return Plan{}, err
	}
	q := p.Callees[0]
	plan := Plan{Source: sha256.Sum256(source), Steps: []Phase{Initiation, Frame, Bounds, Preservation, Decrease}}
	switch {
	case slices.Equal(q.Inputs, []string{"[]uint64"}):
		plan.Invariant = SumSuffix
	case slices.Equal(q.Inputs, []string{"[]string", "string"}):
		plan.Invariant = Membership
		plan.Steps = append(plan.Steps, EarlyReturn)
	default:
		return Plan{}, structured.ErrUnsupported
	}
	plan.Remaining = Variant{Length: len(q.Slots) - 1, Counter: len(q.Slots) - 2}
	plan.Steps = append(plan.Steps, Exit)
	claims, err := structured.RangeChecks(uint8(p.Bits))
	if err != nil {
		return Plan{}, err
	}
	for _, c := range claims {
		plan.Required = append(plan.Required, c.Claim.ID())
	}
	return plan, nil
}

func validated(p *core.Program) ([]byte, error) {
	if p == nil || len(p.Callees) != 1 || p.Callees[0] == nil || p.Callees[0].Step == nil {
		return nil, structured.ErrUnsupported
	}
	if err := core.Validate(p); err != nil {
		return nil, err
	}
	return json.Marshal(p)
}

// Check verifies an application of one of two fixed induction schemas.
// It reconstructs every edge rather than trusting a supplied invariant
// or accepting a checklist alone. A successful match leaves all returned
// range obligations and the selected induction theorem to be discharged.
// No experimental check supplies a source verdict.
func Check(p *core.Program, plan Plan) ([]logic.Located, error) {
	src, err := validated(p)
	if err != nil {
		return nil, err
	}
	if sha256.Sum256(src) != plan.Source {
		return nil, ErrInvalid
	}
	var phases []Phase
	switch plan.Invariant {
	case SumSuffix:
		// At entry 0+sum(xs)=sum(xs). At a cons step associativity
		// modulo 2^64 preserves the equation. At nil the sum is zero.
		phases = []Phase{Initiation, Frame, Bounds, Preservation, Decrease, Exit}
		if plan.Remaining != (Variant{2, 1}) {
			return nil, ErrInvalid
		}
	case Membership:
		// Initially the suffix is the input. A miss drops a nonmatch;
		// a hit proves membership and nil rules it out.
		phases = []Phase{Initiation, Frame, Bounds, Preservation, Decrease, EarlyReturn, Exit}
		if plan.Remaining != (Variant{1, 0}) {
			return nil, ErrInvalid
		}
	default:
		return nil, ErrInvalid
	}
	if !slices.Equal(phases, plan.Steps) {
		return nil, ErrInvalid
	}
	// The schemas permit one read-only slice and no write, alias input,
	// hidden call or precondition. core validates the Go int width and
	// admissible lengths. Thus the transition from -1 to 0 and every
	// increment up to len are representable, including the final guard.
	expected := pattern(p.Package, p.Function, p.Callees[0].Function, p.Bits, plan.Invariant)
	want, err := json.Marshal(expected)
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(src, want) {
		return nil, structured.ErrUnsupported
	}
	checks, err := structured.RangeChecks(uint8(p.Bits))
	if err != nil {
		return nil, err
	}
	if len(checks) != len(plan.Required) {
		return nil, ErrInvalid
	}
	for i, c := range checks {
		if c.Claim.ID() != plan.Required[i] {
			return nil, ErrInvalid
		}
		checks[i].Origin.Program = p.Package + "." + p.Function
	}
	return checks, nil
}

// BindTheorem checks the exact reviewed L8 proof source before adding
// differential examples. The caller must still run the kernel and audit.
// Changing a lemma or proposition requires reviewing its schema again.
func BindTheorem(inv Invariant, src []byte) error {
	const sum = "b0faa35db171894757446c606da7dc26e92b4f98c4e81344092b4594a00703ca"
	const membership = "d595af1d9e275193fca314f5b24b54efee2576df657f037eb9ed8201c2622b96"
	hash := fmt.Sprintf("%x", sha256.Sum256(src))
	if inv == SumSuffix && hash == sum || inv == Membership && hash == membership {
		return nil
	}
	return ErrInvalid
}
