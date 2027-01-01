# Milestone 91 — Write numbers as text, trim a text and panic with a message
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m91_formatting/probes.go) · [Rejected functions](../../../testdata/conformance/m91_formatting/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m91_formatting/verify/) · [Conformance suite](../../../testdata/conformance/m91_formatting/suite.yaml) · [Differential test](../../../internal/core/formatting_test.go)

Three common kinds of code now work:

* `strconv.Itoa(n)`, and `FormatInt`, `FormatUint` and `AppendInt` with a constant base
* `strings.TrimLeft(s, "0123456789")`, `TrimRight` and `Trim` with a constant set of ASCII characters
* `panic(fmt.Sprintf("bad region %q", name))`, `panic(fmt.Errorf(...))`, `panic(err)` and `panic(n)`

## What the proofs establish

* **Unit** removes exactly the digits at the start of a string.
* **Version** returns `v` and the decimal digits of its argument, without a zero in front, for every `uint8`.
* **Region** panics exactly when the name is empty, and **Limit** exactly when the number is out of range.

The contracts cover linux/386 and linux/amd64. The proofs are the same for both Go releases, whose code for sets and for digits differs.

## How it works

### Local arrays of bytes

`strconv` writes digits into a local `[24]byte` and turns a part of it into a string. The model of such an array is a list of bytes, which has no address. That is right only if nothing can see that two names mean the same memory. So a function can use the array in these ways only:

* read and write one element
* copy a part, with `string(a[i:j])` or `append(dst, a[i:j]...)`
* pass one part to a function that only reads and writes its elements

The called function gets a copy of the part and returns its final contents, and the caller puts them back. This works in your own code too. Arrays can have up to 1,024 elements.

### Sets of characters

`strings.TrimLeft` first turns its characters into an array of flags. For constant characters, Vergo runs that function once while it translates, and the model has the finished array. This is a step of the translator that Lean does not check, like the other steps that read Go source. It handles only numbers, Booleans, strings and local arrays, and it gives up on anything else. The differential test compares the result with compiled Go for every byte.

### Panics

The model never had the value of a panic, so any value will do that Vergo can follow to its source. `fmt.Sprintf` is accepted where its text only becomes the value of a panic or the message of an error. As with `fmt.Errorf`, Vergo assumes that the call returns and changes nothing, reports say so, and an argument with a `String` method that Vergo cannot show to be harmless is rejected.

### Smaller models

The Go 1.27 code writes eight digits in each pass of its loop, and Lean first needed more than its time limit for the model. Bounds checks no longer repeat the writes before them where there are three or more, constant strings of 100 bytes and more get a name, and a lookup in a constant string of 100 to 256 bytes uses a table. The wire version is the same, and so are the 64 frozen models.

## Remaining rejections

| Probe | Use |
|---|---|
| Aligned | The text that `fmt.Sprintf` returns, here with a width. [Milestone 92](milestone-92.md) adds simple formats |
| Quoted | `strconv.Quote`. Since [milestone 124](milestone-124.md), it works |
| Accent, Any | A set with characters outside ASCII, or one that is an input |
| Endless | A message that may call a `String` method without an end |
| Alias, Through, Overlap, Kept, Escapes, Grown | A part of an array that is kept, returned, extended or passed twice |
| Snapshot | A copy of an array that is used after a later write. This is safe, but the check of slices does not tell the copy from the array |

`vergo verify` proves rules about the panics and [about trimmed texts](../../rules.md#rules-that-trim-strings). It also proves rules about [numbers in texts](../../rules.md#rules-about-numbers-in-texts).

## Effect on the benchmarks

The number of accepted functions on the [32-module benchmark](../../module-coverage.md) rises from 865 to 910 of 5,476. Lean checks the models of all 45 on both widths. The [rules benchmark](../../rule-coverage.md) has five new rules.

## Checks

The oracle compares 530 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. A separate test compares numbers of every size in four bases, all 256 results of Version and every byte in four sets with the Go release that runs it. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'Number|Trimmed|Formatt|LocalByteArrays'
go test -count=1 ./cmd/vergo -run 'TestConformance/m91'
```
