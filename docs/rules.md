# Write rules in Go

A rule is a Go function that says what must be true of your code for every input. Vergo finds rules the way `go test` finds tests, by name and signature.

```go
// pay_test.go
package pay

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, req uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, req) || req <= paid-refunded
}
```

- **Name.** `Rule` followed by a name that does not start with a lowercase letter.
- **Signature.** At least one input, no type parameters, not variadic, and a single `bool` result. Return `true` for inputs the rule does not cover.
- **Location.** A `_test.go` file, in the package or in its external `_test` package. Rules stay out of your binary and need no Vergo import. `go test` ignores them.

## List the rules

```sh
vergo rules                 # every rule in the module
vergo rules ./pay           # one package
vergo rules -run Refund     # names matching a regular expression
```

| Status | Meaning |
|---|---|
| `ready` | Vergo can model the rule and the code it calls. Nothing has been proved yet. |
| `blocked` | Vergo cannot model the rule or something it calls. The first reason is shown. |
| `invalid` | A `RuleXxx` function in a test file has another signature. The command exits 1, so a mistyped rule is never skipped silently. |

Listing does not need Lean and does not run your code. The status describes the active Go platform. Pass `--json` for the same report as data.

## Watch for overflow inside a rule

A rule uses Go arithmetic, so it can wrap around in the same way as the code it checks. If the code tests `used+n > limit`, a rule that compares `used+n` with `limit` agrees with it even when the sum has wrapped. Write the rule without the overflow, as in `n <= limit-used` when `used <= limit`.

## Current limits

Vergo can list rules in test files but cannot prove them there yet. To prove one today, put it in an ordinary Go file and [register it as a target](modules.md#first-property) with a Lean contract.
