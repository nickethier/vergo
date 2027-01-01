# Milestone 141 — More proofs about Go's own library
Historical, not current behavior.

[All library proofs](../../../stdlib/README.md) · [Insert](../../../stdlib/slices/insert/insert.go) · [Compact](../../../stdlib/slices/compact/compact.go) · [ReadAll with a limit](../../../stdlib/io/readall/limited.go) · [SHA-256](../../../stdlib/crypto/sha256/digest.go) · [Compare](../../../stdlib/internal/bytealg/compare/compare.go) · [The test about fmt.Errorf](../../../cmd/vergo/errorf_source_test.go)

When Vergo cannot translate a function of Go's library, it can trust what the documentation says, and reports name that. The latest language features added several such assumptions. This milestone supports five of them with proofs or a test about Go's own code.

## What is proved

| Function | What the proof says |
|---|---|
| [`slices.Insert`](../../../stdlib/README.md#inserting-into-a-slice) | The result is the elements before the place, the new ones, and the rest. This holds also if the new elements are in the same memory, and nothing else in the memory changes |
| [`slices.Compact`, `slices.CompactFunc`](../../../stdlib/README.md#removing-repeated-elements) | The first element stays, and each other one that is not equal to the one before it, for any comparison |
| [`io.ReadAll(io.LimitReader(r, n))`](../../../stdlib/README.md#reading-everything) on a reader in memory | The result is the next `n` bytes, or all that are left, and no error. The reader and the limit move by the same number |
| [`crypto/sha256`](../../../stdlib/README.md#sha-256) | The checksum is the one that the standard FIPS 180-4 defines, however the bytes are divided over calls of `Write` |
| [`strings.Compare`](../../../stdlib/README.md#functions-written-in-assembly) | The plain Go version returns -1, 0 or 1 in the order of `<` and `==` |

All of them always return. They panic only where Go should: for a place outside the list in `slices.Insert`, and for a reader with a negative position, which no program can make.

For `slices.Insert` and `slices.Compact`, Vergo puts [shorter code](../../../internal/core/slice_sources.go) in the place of Go's when it translates a rule. The proofs cover that code as well, so they show that both give the same result.

For `fmt.Errorf`, a test on every pull request shows that it runs the same code as `fmt.Sprintf`, and that `%w` differs from `%v` only where Vergo's assumption says so.

## What the proofs are about

As in [milestone 120](milestone-120.md#proofs-about-edited-code), Vergo reads a copy of Go's code with a few small edits. For example, `slices.Insert` works on a list that stands for the memory, so that two slices can be parts of the same array. Tests make each copy again from the installed Go release and compare its results with Go. The reasons why the edits keep the result are ours. Lean does not check them.

`strings.Compare` and SHA-256 run in assembly on most processors. The proofs say what the assembly is meant to do, and tests compare the two.

## A change in the compiler

Vergo now verifies a loop that calls a function with a struct that has an array, such as the state of a hash. It translated such code before, but then rejected its own result.

## What is still assumed

The [library page](../../../stdlib/README.md#what-has-no-proof) says why there is no proof for package `context`, for time zones, and for `binary.Read` with a struct. A limit on top of another limit, as in `io.LimitReader(io.LimitReader(r, 9), 5)`, has no proof either.

## Checks

```sh
go build -o /tmp/vergo ./cmd/vergo
sh scripts/verify-stdlib.sh /tmp/vergo
go test -count=1 ./cmd/vergo -run 'Test(Insert|Compact|Compare|SHA256|Errorf|ReadAll).*'
```
