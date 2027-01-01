# Milestone 46 — Methods on structs with unsupported fields
Historical, not current behavior.

[Go methods](../../../testdata/conformance/m46_receivers/probes.go) · [Contracts and proofs](../../../testdata/conformance/m46_receivers/verify/) · [Conformance suite](../../../testdata/conformance/m46_receivers/suite.yaml) · [Field skipping](../../../internal/core/skipped_fields.go)

A method no longer needs a model for every field of its receiver, only for the ones it uses. `Cache.Take` checks a limit and updates two counters. It is now a scan candidate although `Cache` also holds a channel, a pointer to another cache, a callback and a map.

## What the proofs establish

* **Cache.Remaining** returns the unused capacity, and zero when the cache is over its limit.
* **Cache.Full** calls Remaining. It is true exactly when the used amount has reached the limit.
* **Cache.Take** accepts exactly the amounts that fit without overflow. It updates the used amount and a counter in a nested struct, and keeps every other modeled field.
* **Version.Newer** orders two values by major and minor version. Both values have an array of strings and a pointer that it ignores.

## Why skipping is sound

Take two receivers that agree on the modeled fields. If no reachable instruction can observe a skipped field, the method takes the same branches, returns the same result and makes the same writes on both. A skipped pointer may lead anywhere, even back into the receiver, because following it starts by loading the field.

The type alone decides which fields are skipped. Every function in a call graph therefore shares one schema, and validation rejects a graph that disagrees. Skipped fields are listed beside the record's fields, not among them, so no IR expression can name one.

These uses are rejected in every reachable function, including callees:

| Use | Reason |
|---|---|
| Reading, writing or taking the address of a skipped field | It observes or changes the field |
| Comparing two structs | Go compares every field |
| Returning a struct, or assigning a whole one to a receiver field | The model could not tell a kept field from a cleared one |
| Converting to an interface or to another struct type | The value leaves the checked code |

A copy in a local variable or a value argument is allowed, because the same rules apply to the copy.

**Trusted steps.** The Go frontend decides which types have a model and records the skipped fields. Validation checks every later use without the frontend, but it cannot tell that serialized IR omits a field that Go declares. Verification extracts the IR from the source again, so that edit does not survive a replay.

## Model boundary

Only the receiver of the selected method, and structs it contains by value, can have skipped fields. The same type is accepted as a value argument of that method. The following stay outside. [Milestone 102](milestone-102.md) later accepted results, whole assignments to a receiver field, and other structs with such fields.

* functions without a receiver, such as `Free(v Version)`, until [Milestone 51](milestone-51.md)
* methods with a second pointer to the receiver's type
* strings, arrays and slices as fields that a method uses. [Milestone 47](milestone-47.md) adds them.

The list appears in `scan`, `explain`, the contract scaffold, the verification report and a comment in the generated Lean structure. A receipt holds it in both the rendered interface and the assumptions, and the two must match.

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 169 to 238 of 5,476.

## Checks

The [native test](../../../testdata/conformance/m46_receivers/native_test.go) runs each Cache method on three receivers with equal modeled fields. Their skipped fields are empty, unrelated, or point back into the receiver. All three must agree, and no call may change a skipped field. The [oracle](../../../internal/core/skipped_fields_test.go) compares these results with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64.

Eighteen probes check the rejections. Forged IR that compares, returns or stores such a struct, or that has an inconsistent list, fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSkippedField|TestNestedReceiver|TestReadOnlyReceiver'
go test -count=1 ./cmd/vergo -run 'TestConformance/m46'
```
