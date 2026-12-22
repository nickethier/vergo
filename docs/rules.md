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

## Try to break a rule

`vergo try` calls each rule with thousands of inputs and looks for one that makes it return `false`, panic, or never finish. It then simplifies that input and prints it as Go.

```console
$ vergo try -run CanRefund
example.com/pay
  broken   RuleCanRefund

    RuleCanRefund(paid=1, refunded=1, req=18446744073709551615)
    = false

    req is the largest uint64
    pay_test.go:5:6
    Save it as a Go test with vergo try -run '^RuleCanRefund$' -save

0 passed, 1 broken, 0 not tried
```

Here `refunded+req` wrapped around to 0, so the code accepted a refund that is far too large.

- **`passed` is not a proof.** It means Vergo did not find a failing input. It cannot tell you that none exists.
- **`-save` keeps the failure.** It writes a normal Go test next to the rule. The test fails under `go test` until you fix the code or the rule.
- **Runs repeat.** The same code and flags use the same inputs. Pass another `-seed` to try different ones, `-n` to try more, and `-time` to change the limit for each rule.
- **It runs your code.** `vergo try` compiles the package's tests and calls your rules, so use it on code you trust. It does not run your tests or `TestMain`.
- **It does not need Lean.** It also works on rules that `vergo rules` lists as `blocked`, such as rules with loops, slices, strings and floating-point numbers.

Inputs can be booleans, numbers, strings, slices, arrays and structs of these. Vergo cannot make pointers, maps, interfaces, functions, channels, or structs from another package with unexported fields. A rule with such an input is reported as `skipped`. Floating-point inputs are always finite, so NaN and infinities are not tried.

The command exits 1 if a rule is broken, skipped or invalid.

## Watch for overflow inside a rule

A rule uses Go arithmetic, so it can wrap around in the same way as the code it checks. If the code tests `used+n > limit`, a rule that compares `used+n` with `limit` agrees with it even when the sum has wrapped. Write the rule without the overflow, as in `n <= limit-used` when `used <= limit`.

## Current limits

Vergo can list rules in test files but cannot prove them there yet. To prove one today, put it in an ordinary Go file and [register it as a target](modules.md#first-property) with a Lean contract.
