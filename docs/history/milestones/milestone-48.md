# Milestone 48 — Pointer methods of any shape
Historical, not current behavior.

[Go methods](../../../testdata/conformance/m48_methods/probes.go) · [Contracts and proofs](../../../testdata/conformance/m48_methods/verify/) · [Conformance suite](../../../testdata/conformance/m48_methods/suite.yaml) · [Differential test](../../../internal/core/pointer_methods_test.go)

Before this milestone, a pointer method that only reads its receiver could take no arguments and had to return one scalar. A method that writes could not loop or call anything. Even `func (s *Set) Name() string` was rejected. Both kinds of method can now take arguments, loop, call functions and other methods of the same receiver, and return any results that a value function can.

## What the proofs establish

* **Set.Has** takes an index, calls a method that returns an error, and tests one bit. A bit outside the set is absent. The method panics when the word that should hold the bit is missing.
* **Set.Sum** loops over a slice field. One loop visit for each word and one more are enough to return the sum.
* **Counter.AddTwice** calls a writing method, changes a field itself, then calls the method again. The second call sees both earlier changes.
* **Counter.Rename** returns an error and leaves the receiver unchanged, or stores the new label.
* **Counter.Reset** clears an array in a loop. Five visits are enough, and only the label survives.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

A method on a pointer is modeled as a function of the receiver's contents. That is correct while no other code can reach the receiver, so Vergo now checks every use of the receiver itself instead of allowing a short list of instructions:

| Use of the receiver | Decision |
|---|---|
| Read or write a field, or copy the whole struct | Accept |
| Call a method on the same receiver | Accept, and check that method in the same way |
| Pass it, or the address of a field, to any other function | Reject |
| Return it, store it, capture it, compare it or convert it to an interface | Reject |
| Use it in `defer` or `go` | Reject |

A method counts as writing when it, or a method it calls on the same receiver, stores to a field. The caller must then provide exclusive access.

A call of a writing method takes the current contents and gives back the new contents. The validator replays the stores and calls of each path in order. It rejects a call that gets any other state, and a call whose new state is dropped. In a loop, the receiver is part of the state that passes from one visit to the next.

Go leaves the order open when one expression reads a field and also calls a method that changes it. For `return c.total + c.raise(1)`, the SSA form that Vergo translates reads `total` first, but the Go compiler reads it after the call, so the two give different sums. Vergo rejects such a statement. It accepts the read when Go fixes the order: in another statement, on the other side of `&&` or `||`, or in the operands of the call itself. Reading a field that the call never changes is also fine.

The [rule for arrays and slices](milestone-47.md#why-a-slice-needs-its-own-rule) also follows calls. `Counter.Mix` is rejected because its slice argument may point into the array that a method it calls changes.

## Model boundary

Storing a slice argument in a field, as in `Set.Load`, makes the receiver share memory with the caller. The model describes the contents when the method returns, not later changes through the caller's slice.

These stay outside:

* a second pointer to the same type, as in `a.Equal(b)`, when the struct has strings, arrays, slices or fields without a model
* methods of a nested field that take its address
* assigning the whole struct, when it has fields without a model
* a loop that calls a function that can panic, or that returns a string or a struct. Loops in plain functions have the same limits.
* a writing method that calls a function with a loop

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 277 to 369 of 5,476. Lean confirmed that the generated model agrees with the extracted code for 91 of the 92 new functions. For the other, `BitSet.Rank`, Lean runs out of its time limit. The same code as a plain function does too.

## Checks

The oracle compares 115 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include wrapped totals, negative and one-past-the-end indices, and loops with one unit of fuel too few. A native test shows the shared memory that the rule for `Counter.Mix` guards against. Forged IR that calls a method on an old state, drops what a call or a store wrote, loops over the first state or adds a slice that may share a written array fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestPointerMethod'
go test -count=1 ./cmd/vergo -run 'TestConformance/m48'
```
