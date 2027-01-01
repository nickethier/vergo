# A refund that must not wrap

`CanRefund` decides whether a refund is allowed. The tests in this folder pass
for both the wrapping version and the fixed one.

## The bug

The first version adds before it compares:

```go
func CanRefund(paid, refunded, amount uint64) bool {
	return refunded+amount <= paid
}
```

`refunded+amount` can be too big for a `uint64`. The sum wraps to a small
number, so the function allows an enormous refund.

## The rule

A refund never exceeds what is left of the payment.

```go
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
```

## Reproduce the counterexample

Put the wrapping return back in `pay.go`, then from this directory run:

```sh
vergo try
```

Vergo reports:

```text
broken  RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)
        amount is the largest uint64
```

The tests still pass. Restore the fixed return afterwards.

## Run the fixed code

The files in this folder already use the fix, which compares without adding:

```go
return refunded <= paid && amount <= paid-refunded
```

From this directory:

```sh
vergo verify ./...
```

## Expected outcome

With Lean installed, `vergo verify ./...` prints `proved  RuleCanRefund`.
Without Lean, `vergo try` prints `passed  RuleCanRefund`. A pass from `try` is
a test of the inputs it called, not a proof.
