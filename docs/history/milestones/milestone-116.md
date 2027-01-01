# Milestone 116 — Iterators and more function values
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m116_iterators/probes.go) · [Rejected functions](../../../testdata/conformance/m116_iterators/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m116_iterators/verify/) · [Conformance suite](../../../testdata/conformance/m116_iterators/suite.yaml) · [Iterators](../../../internal/core/inline.go) · [Structs with functions](../../../internal/core/function_fields.go) · [Loops in any order](../../../internal/core/any_order.go) · [Comparison with Go](../../../internal/hunt/testdata/iterators)

[Milestone 94](milestone-94.md) let Vergo follow functions that code passes as values. Reports from real projects showed five shapes that it still rejected:

| Shape | Example |
|---|---|
| A loop over an iterator, your own or from Go's library | `for part := range strings.SplitSeq(s, ".")` |
| A literal that writes to a map | `add := func(k, v string) { tags[k] = v }` |
| A returned function that changes a variable it keeps | `return func(c *config) { if p == 0 { p = 8080 }; c.port = p }` |
| A function in the field of a struct, also compared with nil | `Option{apply: func(b *Box) { b.Low = x }}` |
| A loop over a map that a function returned | `for k, v := range Tags(app, env)` |

All of them now work. A struct field can also be a slice of floating-point numbers.

## How it works

A copy of the Go code has the function written out where it is used. The copy is ordinary typed Go and goes through the same translation, validation and proof steps as any other function. There is no new operation in the IR and no new trusted assumption. Vergo tries a copy only after its other models have failed, so earlier models stay as they are.

**Iterators.** The copy of a loop has the code of the iterator, with the body of the loop in place of each call of `yield`. So Lean sees the loops of the iterator, and Vergo proves rules about them as it does for loops that you write yourself.

**Literals that write to maps.** A model has no address for a map, so a function that writes to one has to be the function that made it. The copy has the code of the literal at each call.

**Variables that a returned function keeps.** `Retries(3)` makes a new variable with every call, and the function that it returns changes it. The copy declares that variable next to the call, once for each call.

**Structs with functions.** The copy has no such struct. It has a variable for each ordinary field, and knows the function in each other field. That is right only if nothing changes the struct or takes its address, and Vergo checks this.

## What the proofs establish

* **EmptyPart** loops over `strings.SplitSeq`. It finds an empty part in exactly the right texts, for every text of up to four characters from a letter and the separator.
* **Tickets** has two functions with a count of their own. The calls of one do not change the other.
* **Fees** passes a list of structs. The one whose function is nil is left out.
* **Repeated** loops over a map that another function filled. It is true if a number occurs twice, for every list of up to three numbers from 0 to 2.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

* **A loop that stops early.** `break`, `return` and a jump to an outer label make `yield` return false. The copy leaves the loop at once, which is right only if the iterator does nothing after that. Vergo accepts `if !yield(x) { return }`, a last call `yield(x)` and the like. **Finished** goes on after `yield` returns false, so it is rejected. If the body of the loop never stops early, any iterator is fine.
* **The order of evaluation.** Code that is written out runs before the statement with the call. Vergo does this only if nothing earlier in the statement could tell the difference. Otherwise it rejects the function.
* **Two uses of one iterator.** **Resumed** loops over an iterator that counts down, stops, and loops again. The second loop goes on where the first one stopped, because both use the same variable. An early version set that variable again at the second loop. The comparison with compiled Go found this before the code was merged.
* **A copy of a struct.** `for x := range s.Up()` keeps a copy of `s` if `Up` has a value receiver. **Sum** changes `s` in the loop, and the iterator does not see it. **Moved** has a pointer receiver, and its iterator does.

### Loops over a map of the function

Go visits a map in any order, and the model of a map that the function made has only one. Vergo accepts a loop over it if every order gives the same result:

* All ways to leave the loop early do the same, and it does not depend on the entry. **Stopped** leaves with a sum that does, and **First** returns a key.
* What a pass changes outside of the loop is one constant, or a sum, product or bit operation of whole numbers, and the loop does not read it.
* Every expression in the loop has a value without a panic or an effect. **Inverse** can divide by zero, so the order decides whether it panics or returns.
* The keys are whole numbers, strings or Booleans. A NaN is in a map, but looking it up does not find it.

## Tests

`internal/hunt` compares models with compiled Go on 386 and amd64. Three new packages in [its test data](../../../internal/hunt/testdata) have about 100 functions with these shapes, and the nightly run also executes their models in Lean. The random functions that it writes every night can now have iterators, structs with functions, literals that write to maps, and loops in any order.

## Model boundary

| Probe | Use |
|---|---|
| Finished | An iterator that goes on after the loop stops |
| Every | An iterator from an unknown caller |
| First, Stopped, Inverse | A loop over a map whose result depends on the order |
| Swapped | A struct with a function that the code changes |

These stay unsupported too:

- `for yield(x) { … }`, `a := yield(1) && yield(2)`, and an iterator that passes its `yield` to another function.
- A function in a package variable, one that depends on a branch, and one that is returned beside another result.
- `goto` and `defer` in a loop over an iterator.
- `maps.DeleteFunc`, and a literal that writes to a map in a condition after `&&` or `||`.

Vergo cannot prove every rule about such code. Two loops in a row, which an iterator over two lists has, are often too much for the automatic proofs. So are most rules about the parts of `strings.SplitSeq`, for which `strings.Split` has [proofs of its own](milestone-77.md), and about a map that a loop fills.
