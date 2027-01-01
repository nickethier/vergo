# Milestone 142 — Comparing errors from outside the checked code
Historical, not current behavior.

A store can return any error. A rule can now check that a caller passes that error back unchanged, even when the rule takes it as an input.

```go
func RuleReturned(id string, e error) bool {
    _, got := (Manager{Failing{e}}).Load(id)
    return id == "" && got == ErrEmpty || id != "" && got == e
}
```

The [proof tests](../../../cmd/vergo/prove_error_equality_test.go) include this rule. They also check that Vergo proves neither that two arbitrary errors are always equal nor that non-nil ones are always different.

## What the proof assumes

If the usual model cannot compare the errors, Vergo tries again with an identity for each outside error. Nil and known package variables still have their own tags. For other errors, equal identities mean equal errors. The model allows the same identity on different inputs and different identities for errors with the same message.

This requires the named assumption `comparable_errors`. An outside error holds a value that Go can compare and that equals itself. A slice can cause a panic and a floating-point NaN fails the second condition. The [module check](../../../internal/core/error_identities.go) refuses this model if a local error type could have either problem. It also refuses comparisons when local constructors could give unrelated errors the same identity.

The [model tests](../../../internal/core/error_equality_test.go) check replay and confirm that comparisons with nil and known package variables keep their old assumptions. See [the module guide](../../modules.md) for the limits.
