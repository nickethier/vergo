// Package contract provides type-checked markers for Vergo specifications.
// External specifications belong in _test.go files. Calls have no runtime
// checks. Arguments are evaluated by Go unless guarded by Spec.
package contract

// Spec guards an inline specification.
const Spec = false

// C is the context of a single contract.
type C struct{}

// For selects the target of an external contract.
func (C) For(target any) {}

// Requires states an obligation for callers.
func (C) Requires(condition bool) {}

// Ensures states a guarantee on normal return.
func (C) Ensures(condition bool) {}

// Assert marks a local obligation in an experimental guarded range block.
func (C) Assert(condition bool) {}

// Invariant marks a condition at the start of each visited range body.
func (C) Invariant(condition bool) {}
