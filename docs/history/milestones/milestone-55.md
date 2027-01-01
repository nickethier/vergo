# Milestone 55 — Slices of strings, Booleans and structs
Historical, not current behavior.

[Go functions](../../../internal/core/testdata/lists/lists.go) · [Differential test](../../../internal/core/lists_test.go) · [Rules](../../../cmd/vergo/prove_loop_test.go)

Vergo could read a slice only when its elements were numbers. Now an input can also be a slice of strings, Booleans or structs, such as `[]string` or `[]Item`. A function can take several slices, and loops can read all of them.

## How it works

Such a slice becomes a Lean list of the element's own type. An element is read only after its bounds are checked. `for _, it := range items` copies the element into a variable, so a loop can now have a struct variable that starts at zero on every pass.

The model gives every element one value for the whole call. That is sound only if nothing can write an element, so these are rejected.

- Writing an element or one of its fields.
- Taking the address of an element, for example to call a pointer method on it.
- Passing the slice to a pointer method that writes its receiver, because the receiver could be one of the elements.

The report states the remaining assumption, as it does for slices of numbers: no other goroutine changes the slice during the call.

A struct in a slice can have [fields without a model](milestone-51.md) under the same rules as a struct input. The report lists them.

## Limits

These are still rejected.

- Slices of slices, pointers, interfaces, errors or complex numbers.
- A slice of strings, Booleans or structs inside a struct, as a result, or as a variable that changes in a loop.
- `xs[1:]`, `append` and comparison with `nil`.
- Passing an element that is a string or struct to a helper function inside a loop. A helper that takes numbers and Booleans works.

## Checks

The oracle calls twelve compiled Go functions with every combination of a few boundary inputs, such as empty slices, empty strings, invalid UTF-8, negative indexes and indexes past the end. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64. It also checks that one unit of fuel less is too little.

Twenty-four functions that write, share or carry such a slice, or use an unsupported element, are rejected, and so is forged IR that stores into one, returns one or keeps one in a loop variable.

`vergo verify` proves nine true rules about searches, counts and maximums over these slices, and none of four false ones. The [rules benchmark](../../rule-coverage.md) rises from 19 to 20 settled rules of 21, and the [32-module benchmark](../../module-coverage.md) from 407 to 416 accepted functions of 5,476.

With Lean 4.22.0 on PATH, run

```sh
go test -count=1 ./internal/core -run TestList
go test -count=1 ./cmd/vergo -run TestListRules
```
