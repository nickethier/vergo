# Milestone 83 — Structs lent to another function

[Go functions](../../testdata/conformance/m83_lent/probes.go) · [Rejected functions](../../testdata/conformance/m83_lent/rejected.go) · [Contracts and proofs](../../testdata/conformance/m83_lent/verify/) · [Conformance suite](../../testdata/conformance/m83_lent/suite.yaml) · [Interfaces](../../internal/core/known_interfaces.go) · [Differential test](../../internal/core/lent_structs_test.go)

Code that decodes a message often makes a reader and passes it to helpers. Vergo could follow a struct only through its own methods. It now also follows one that is passed as the first argument of a function, directly or as an interface:

```go
func number(r io.ByteReader) (uint64, error) { /* a loop that calls r.ReadByte */ }

func Number(data []byte) (uint64, error) { return number(bytes.NewReader(data)) }
```

## What the proofs establish

* **Skip** never changes the data of its cursor. If it returns false, it leaves the cursor alone.
* **Ends** subtracts the second byte from the first. It panics if there are fewer than two.
* **Number** reads a byte below 128 as a number, and an empty message as an error. The reader is the `bytes.Reader` of the standard library.
* **Read** passes its reader on to a function that reads two numbers from it.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

**A pointer as the first argument.** The called function is treated like a method whose receiver is that parameter. So the checks of [Milestone 48](milestone-48.md) hold inside it: it cannot keep the pointer, compare it with another one, or pass it on except to a method or to a function that follows the same rules. The caller gives the contents of the struct and gets the new ones back, as in [Milestone 49](milestone-49.md). The validator replays these calls like calls of methods. A struct that is passed twice in one call is rejected, because the function would hold two names for it.

**An interface as the first argument.** When a function passes a pointer to its own struct, the type behind the interface is known. Go then calls the method of that type, so Vergo replaces each call through the interface by a call of that method before it builds the model. This holds for one function under proof at a time. If two calls pass structs of different types to one function, there is no single method, and Vergo rejects the caller. It also rejects a function that takes the type out of the interface. The interface is never nil here, because the pointer is not nil.

**A function that is proved on its own.** `Skip` can be a target, although its caller is unknown. Its report then lists an assumption: the pointer is not nil, and nothing else reads or changes the struct during the call. Vergo uses this model only if it has no other for the function. It does not use it if the function compares the pointer with nil, or for a [Go rule](../rules.md), because a rule should also hold for nil.

## Methods with loops

A method or function that changes its struct in a loop can now call one that can panic, as `Drain` does. `bytes.Reader.ReadByte` counts as one, because Vergo does not prove that its index is in range. If such a call panics, the model does not describe what was already written, and the report says so. A struct in a local variable is gone after a panic, so this matters only for the target itself.

## Model boundary

| Probe | Use |
|---|---|
| Shared | One struct passed twice in a call |
| Second | A struct passed as another argument than the first |
| Kept | A function that stores the pointer |
| Unordered | A field read in the same expression as a call that changes it |
| Mixed | Structs of two types passed to one interface parameter |
| Asserted | A type assertion on the interface |
| Open | An interface whose type no caller gives |

`binary.ReadUvarint` is not supported yet. It compares an error with `io.EOF`, and the model knows only whether an error is nil.

## Effect on the benchmarks

The [32-module benchmark](../module-coverage.md) rises from 818 to 819 accepted functions of 5,476, and Lean accepts the new model. It comes from the support for more loops behind calls. No function there was blocked by a lent struct alone. The [rules benchmark](../rule-coverage.md) gains two rules. The proof that packing no items changes nothing is automatic. Vergo now also models a rule that an empty message has no stamp, but its automatic proofs do not settle it. That makes 66 of 73.

## Checks

The oracle compares 91 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Seven Go functions outside the model are rejected. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestLentStruct'
go test -count=1 ./cmd/vergo -run 'TestConformance/m83'
```
