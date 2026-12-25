# Milestone 80 — Structs whose methods are called in a loop

[Go functions](../../testdata/conformance/m80_tally/probes.go) · [Contracts and proofs](../../testdata/conformance/m80_tally/verify/) · [Conformance suite](../../testdata/conformance/m80_tally/suite.yaml) · [Differential test](../../internal/core/loop_structs_test.go)

Code that checks a string or a list often keeps its findings in a struct and calls a method on it for each element. Vergo now models such a loop, in a function or in a [Go rule](../rules.md):

```go
func Scan(s string) bool {
	var t Tally
	for i := 0; i < len(s); i++ {
		t.Mark(s[i])
	}
	return t.Failed()
}
```

## What the proofs establish

* **Scan** finds nothing in a string without a `!`.
* **Fill** returns the struct that its loop filled, with the exact count of bytes.
* **Opened** gets its struct from a constructor that can fail. It returns the error, or leaves the loop early.
* **Votes** changes an array inside its struct.
* **Read** calls a method that panics at the end of its data. It returns the sum of two bytes, or panics if there are fewer.
* **Tally.All** is a method that calls another method of its receiver in a loop.

The contracts cover linux/386 and linux/amd64.

## Reading bytes

A struct from the standard library works in the same way. `Number` reads a `bytes.Reader` one byte at a time. Vergo translates `bytes.NewReader` and `ReadByte` from their Go source, so it assumes nothing about them:

```go
r := bytes.NewReader(data)
for shift := uint(0); shift < 35; shift += 7 {
	b, err := r.ReadByte()
	if err != nil {
		return 0, err
	}
	// ...
}
```

The reader has to stay in the function that makes it. Passing it to another function is not supported yet.

## Why this is sound

[Milestone 49](milestone-49.md) models a struct in a local variable as a value, because Vergo checks that nothing else can reach its memory. A loop now keeps that value from one pass to the next, like a number. In Lean, it is an argument of the generated `step` function.

* The checks on the address of the struct stay the same, and hold for the whole function. A loop that exchanges two pointers is rejected, because the model would not know which struct each one means. `Swapped` is an example.
* Each struct has a place of its own in the loop state, listed as `struct_slots` in the IR. The validator replays the writes and calls of every pass. It rejects a pass that loses a change, exchanges two structs or gives an old value to the next pass.
* A struct that is declared inside the loop starts at zero in each pass.
* A panic in a method ends the whole function. The struct is a local variable, so nothing can see what the method had changed.
* A struct from a constructor can enter the loop only after the code has found the error to be nil.

A caller of such a function can use its result, as in `!Scan(s)` or `n, err := Number(data)`. The struct can have [fields without a model](../modules.md#fields-without-a-model), also when only the called function has the struct.

## A fix for methods that call methods in a loop

`vergo verify` stopped with `inconsistent receiver domains in rendering evidence` on a method whose loop calls another method of its receiver. The check of the report did not know this shape, which [Milestone 48](milestone-48.md) had added to the model. `Tally.All` covers it.

## Model boundary

These stay outside:

* a method with its own loop, called on a local struct, until [Milestone 67](milestone-67.md)
* a local struct whose address is passed to a function, as in `decode(bytes.NewReader(data))`
* a loop that chooses between two structs through a pointer
* an error that the loop itself compares with nil

The [32-module benchmark](../module-coverage.md) stays at 727 accepted functions of 5,476. No function there was blocked by this shape alone. The [rules benchmark](../rule-coverage.md) gains three rules. The proof that an empty coupon code is invalid is automatic. Vergo now also models a rule that a loop counts every byte, and one that an empty message has no number, but its automatic proofs do not settle them. That makes 48 of 53.

## Checks

The oracle compares 121 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Six Go functions outside the model are rejected. Forged IR that loses a write, exchanges two structs or names a wrong place for one fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestLoopStruct'
go test -count=1 ./cmd/vergo -run 'TestConformance/m80'
```
