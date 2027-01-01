# Milestone 56 — Tables of constants and rotations in other packages
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m56_tables/probes.go) · [Rejected functions](../../../testdata/conformance/m56_tables/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m56_tables/verify/) · [Conformance suite](../../../testdata/conformance/m56_tables/suite.yaml) · [Tables](../../../internal/core/tables.go) · [Differential test](../../../internal/core/tables_test.go)

Vergo translates a call into another package from the Go source that the build selects. The call is blocked only when that source uses something Vergo does not support. For functions such as `utf8.DecodeRuneInString` and `bits.TrailingZeros64`, that was a table of constants in a package variable. For `bits.RotateLeft64` it was a shift by a computed distance. Both now work, in called packages and in your own.

No function got a built-in model. The proofs are about the same source that the build compiles.

## What the proofs establish

* **Days** reads the length of a month. An index outside the table panics, and every month has 28 to 31 days.
* **Marked** reads a Boolean table with an index that always fits, so its model has no panic.
* **Lowest** calls `bits.TrailingZeros64`. The result is 64 for zero and a bit position for everything else.
* **First** calls `utf8.DecodeRuneInString`. An empty string gives U+FFFD and no bytes. An ASCII character is itself and takes one byte.
* **Mix** is one round of a hash. It equals a rotation, a multiplication and an addition of 64-bit words.

The contracts cover linux/386 and linux/amd64.

## When a table is fixed

A package variable is a fixed table when all of this holds:

* It is an array of 1 to 256 bytes or Booleans, or of structs with only such fields.
* Its declaration sets it with constants, or leaves it zero.
* Every other use in its package reads an element, a field of one, or the whole array.

Vergo looks at all functions of the package, including methods of generic types, function literals and `init`. A write or an address taken anywhere disqualifies the table. The native test calls the rejected functions and shows that their tables do change.

An index keeps its bounds check unless its form shows that it fits. A 64-bit index on a 32-bit platform could wrap into the table when it becomes an int, so Vergo rejects it there unless it is provably small, as in `table[i&3]`.

## Trusted steps

Verification reports a new assumption for each function that reads a table: nothing except the Go code of its package changes the table, and package initialization has finished. Assembly, `unsafe` and `linkname` are outside what Vergo reads. Another package could assign an exported table, and Vergo does not look for that. Rotations need no assumption.

No IR operation or wire version was added. The 64 frozen models did not change.

## Large constants

Lean's kernel could not check some functions that Vergo already accepted. A 64-bit word multiplied by a constant such as 11400714785074694791 failed with "deep recursion detected", because the kernel tried to count up to it. Such functions now get an agreement proof that rewrites one step at a time. **Mix** and **Step** cover this.

## Remaining rejections

[Milestone 64](milestone-64.md) later added variables of other types.

| Probe | Table |
|---|---|
| ReadWritten, ReadReplaced, ReadField | A function writes an element, the whole table or a field |
| ReadStarted | `init` writes it |
| ReadGeneric, ReadCaptured | A generic method or a function literal writes it |
| ReadPointed, ReadSliced | Its address is taken, or it is sliced |
| ReadComputed | An element is not a constant |
| ReadLong | It has more than 1,024 elements |

`unicode.IsUpper` and similar functions stay blocked, because they read tables through pointers. `strings.Index` and `strings.Contains` stayed blocked, because their search is written in assembly. [Milestone 60](milestone-60.md) accepts them for one byte.

Go rules can call functions that read tables, but `vergo verify ./...` does not prove such rules on its own yet. It still looks for failing inputs. A proof in Lean works, as the contracts above show.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 395 to 407 of 5,476. Ten of the 12 are in xxhash, one is in uuid and one in x/mod. Lean confirmed that the generated model agrees with the extracted code for all 12, on both platforms. The [rules benchmark](../../rule-coverage.md) does not change.

## Checks

The oracle compares 234 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include every kind of invalid UTF-8, indexes just outside each table, and rotations by negative and very large distances. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTable'
go test -count=1 ./cmd/vergo -run 'TestConformance/m56'
```
