# Milestone 64 — Package variables that only their declarations set
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m64_variables/probes.go) · [Rejected functions](../../../testdata/conformance/m64_variables/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m64_variables/verify/) · [Conformance suite](../../../testdata/conformance/m64_variables/suite.yaml) · [Variables](../../../internal/core/variables.go) · [Differential test](../../../internal/core/variables_test.go)

Go code often keeps its settings in package variables, such as `var maxRetries = 5` or `var limits = map[string]int{"free": 10, "pro": 100}`. Vergo rejected every function that read one, except for [error variables](milestone-52.md) and [tables of bytes](milestone-56.md). Now a function or a [Go rule](../../rules.md) can read any variable that only its declaration sets, and look up elements and keys in it.

## What the proofs establish

* **Find** looks up a struct in a map. An unknown name gives the zero struct and `false`.
* **Level.Shift** computes a map key. The sum wraps to eight bits before the lookup.
* **Weekday** reads a slice. An index outside it panics.
* **Known** and **Capacity** loop over a slice of strings and a slice of structs. Both end after four visits to the loop header.

The contracts cover linux/386 and linux/amd64.

## When a variable is a constant

Vergo reads a variable from its declaration when all of this holds:

* The declaration gives it numbers, Booleans, strings or errors, or arrays, structs, slices and maps of them.
* Every other use in its package only reads it. Vergo looks at all functions of the package, including methods of generic types, function literals and `init`.
* A slice or a map from the variable goes nowhere that could write to it. Returning one, passing it to a function that could write to it or appending to it disqualifies the variable, because the caller could change the shared memory.

A variable without an initial value is zero, so `var debug bool` works. A string or a slice of bytes is the exception. The linker flag `-X main.version=1.2` and the `//go:embed` directive set them without a trace in the Go code, so Vergo rejects one without an initial value.

A part that the declaration computes, as in `{"a": len(name)}`, has no value in the model. The other parts keep theirs, but a lookup that could reach the computed part is rejected.

## The model

A read with a constant index or key is a constant. A computed one becomes a new IR operation, `lookup`, that compares the key with each constant key in turn and ends with the value for all others. For a map, that is the zero value. An index keeps its bounds check, which leaves only the last element for the end. The validator requires constant entries of the right types.

This makes a term as long as the map, so Vergo accepts up to 128 keys. Tables of bytes and Booleans keep their compact form. [Milestone 81](milestone-81.md) added slices and arrays of up to 1,024 elements, as a list.

A loop does not carry the variable as state. It reads the same constants on each visit.

## Trusted steps

Reports name every variable that a proof depends on, with one assumption: nothing outside the Go code of its package changes it, and package initialization has finished. Another package could assign an exported variable, and the flag `-X` could replace a string that has an initial value. Vergo looks for neither. Assembly, `unsafe` and `linkname` are outside what it reads, as in Milestone 56.

## Proofs of Go rules

`vergo verify ./...` proves rules about such functions on its own. A loop over a package variable takes a known number of visits, so the proof can follow them one by one instead of guessing an invariant. It does so for up to 32 visits. The [test](../../../cmd/vergo/prove_test.go) proves five rules, one of them about a list of 12 currency codes. Two false rules are reported as broken, with an input that shows why.

## Remaining rejections

| Probe | Variable |
|---|---|
| ReadWritten, ReadDeleted, ReadCleared, ReadReplaced | A function changes the map |
| ReadStarted | `init` changes it |
| ReadReturned, ReadSorted, ReadCopied, ReadAppended | The slice goes to code that could change it |
| ReadAliased, ReadNested | A local variable or a map entry leads to its memory |
| ReadCounted | A pointer method changes it |
| ReadBacking, ReadShared | Two variables share memory |
| ReadVersion, ReadLicense | A string without an initial value |
| ReadComputed | A lookup could reach a computed value |
| ReadLong | More than 1,024 elements |
| ReadGrid | Two computed indexes |
| ReadRatio | Floating-point keys |
| Every | A loop over a map |

The native test changes these variables and shows that the reads differ.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 4 of 5,476. That is few, because most library functions that read a variable also need something else. Nine functions are blocked by package variables alone. Six of them read variables that really can change, or strings that a linker flag sets. The other three read tables of more than 128 numbers or 256 bytes.

The [rules benchmark](../../rule-coverage.md) gains two rules, about a map of limits and a retry count. Vergo proves both.

## Checks

The oracle compares 122 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include unknown and empty keys, keys that wrap, nil and empty slices, and indexes just outside each slice. Forged IR with a computed entry, a wrong type or a missing assumption fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestVariable'
go test -count=1 ./cmd/vergo -run 'TestConformance/m64|TestVerifyVariableRules'
```
