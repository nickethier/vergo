# Milestone 125 — Contexts and functions that code from outside calls
Historical, not current behavior.

[Calls that get functions](../../../internal/core/outside_code.go) · [Contexts](../../../internal/core/contexts.go) · [Checksums](../../../internal/core/digests.go) · [What the code may still read](../../../internal/core/handovers.go) · [Test functions](../../../internal/core/testdata/outsidecode/code.go) · [Comparison with Go](../../../internal/hunt/testdata/handed) · [True and false rules](../../../cmd/vergo/prove_callbacks_test.go) · [Benchmark rules](../../../testdata/rules/shop/outbox_test.go)

Most methods of a service call a store, and the store gets a context, a list or a function:

```go
func (o *Outbox) Summarize(ctx context.Context, customer string, limit int) (OutboxSummary, error) {
	var sum OutboxSummary
	if limit <= 0 {
		return sum, errOutboxSize
	}
	err := o.store.Each(ctx, customer, func(p Pallet) bool {
		if sum.Pallets >= limit {
			sum.Cut = true
			return false
		}
		sum.Pallets++
		return true
	})
	if err != nil {
		return OutboxSummary{}, fmt.Errorf("summarize %q: %w", customer, err)
	}
	return sum, nil
}

func RuleSummaryWithinLimit(o *Outbox, ctx context.Context, customer string, limit int) bool {
	if o == nil {
		return true
	}
	sum, err := o.Summarize(ctx, customer, limit)
	return err != nil || sum.Pallets <= limit
}
```

Vergo rejected such a method at its first call to the store. It now proves this rule. The [guide](../../modules.md#hand-over-a-list-map-or-pointer) says what works.

## Lists, maps and pointers

The code outside can keep a list and change it at any time. The model does not describe that. Instead, Vergo checks that the checked code never reads anything that the list leads to after the call, under any name and in any function that it calls. It can use the length, because no other code can change that.

Two kinds of code would fail a check that looks only at types, so the check also knows this:

- **New memory.** Code that sends batches makes a new list after each call. A pointer that the code had before it made a list cannot lead to it.
- **Paths that Go never takes.** In `if err := flush(); err != nil { return err }`, the code after the call runs only if `flush` succeeded, and `flush` then set the list to nil.

## Functions

A call that hands over a function becomes the call and a loop:

```go
err := s.Each(func(id string) bool { n++; return true })

err := each(s)          // any error
for range times(s) {    // any number of passes
	id := gives(s)      // any text
	n++
}
```

`times` and `gives` are unknown calls, as in [milestone 105](milestone-105.md). What the function returns has no effect, because the store may ignore it. The body is now part of the function around it, so it can read and change its variables. If the function fills a struct, the copy has one variable for each field, and the prover sees an ordinary loop.

A loop over an iterator from outside is the same loop, with `break` and `return` as they are.

## Other interfaces

Libraries ask whether a store has newer methods too: `if c, ok := s.(StoreWithContext); ok`. The answer is one more unknown value, which is nil if the store has no such methods. If the store can be one of the types in the checked code, Vergo rejects the question, because it would have to follow their methods.

## Contexts

Vergo has no channels. A `select` that waits for `ctx.Done()` asks for `ctx.Err()` instead, and takes that case if it is not nil. It can take the case of a timer or `default` at any time. `context.WithTimeout` and the like return a new context, whose `Err` is another unknown call. Inside the case for `ctx.Done()`, `ctx.Err()` is the error that the `select` saw. Any other two calls of `Err` are unrelated.

## Checksums

`sha256.Sum256(b)` is an opaque function of the bytes:

```lean
opaque sha256 (text : List (BitVec 8)) : Vector (BitVec 8) 32 := Vector.replicate 32 0
```

A hash from `sha256.New` is the list of the bytes that it got. A rule can prove that a cache key does not depend on a field. It cannot prove that two keys differ. `hex.EncodeToString` is ordinary Go code.

## What a proof assumes

Reports name each of these only where a proof uses it:

- Code from outside calls a function that it got only before its own call ends, one call at a time, and at most as often as an `int` can count. An iterator that it returns is not nil.
- Every `context.Context` behaves as package context documents.
- A checksum of package `crypto/sha256` depends only on the bytes. Go computes it in assembly on most processors.

## Why this is sound

- **Compared with real Go.** The [tool that looks for wrong models](../../testing-and-ci.md) writes the code outside. That code changes every list, map and struct that it gets, and calls the functions with random arguments. The tool compared functions written for this milestone and random ones, on amd64 and 386.
- **It found a mistake.** A first version accepted code that goes on with a list after a failed call: `if s.Save(batch) != nil { continue }`. The tool had missed it, because it changed each number in a way that a second call undid. Both are fixed, and [the functions](../../../internal/hunt/testdata/handed/batches.go) are part of the tests.
- **False rules fail.** The tests give Lean false rules without a search first: the function runs at least once, the store passes its error on, a context with a timeout is not done, and different texts have different checksums.

## Model boundary

| Go code | Why |
|---|---|
| `s.Save(batch); batch = batch[:0]` | The store may still have the list |
| `s.Each(func(f func(int)) { f(1) })` | The checked code would call an unknown function that may call back |
| `case n := <-events` | No model of channels |
| `s.Log(order)` with a pointer or struct as `any` | The code outside could call its methods |
| `return n, flush()` where `flush` changes `n` | Go does not say which comes first |
| A rule about what the store got | The model does not record it |
| `md5`, `hmac`, `base64` | Only SHA-256 and hexadecimal text have a model |
