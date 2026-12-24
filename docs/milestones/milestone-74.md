# Milestone 74 — Indexes of every integer type

[Go functions](../../internal/core/testdata/indexes/indexes.go) · [Differential test](../../internal/core/indexes_test.go) · [Lowering](../../internal/core/indexed_access.go)

Vergo accepted an index only when its type was `int`. Bit sets index with `words[n>>6]`, where n is a `uint64`, and readers keep their position in an `int64`. Now an index of a slice, array, string or constant table can have any integer type.

## How it works

The model converts the index to `int` and checks that. Go checks the index in its own type, so the two must agree on every value.

- A narrower type fits in an `int`, so the value does not change.
- A type as wide as `int`, such as `uint`, can wrap to a negative number. Go panics for the value and the model panics for the negative number, because no collection is longer than the largest `int`.
- A type wider than `int`, such as `uint64` on linux/386, could wrap back into range: 1<<32 would become 0. The model first moves the value to the nearest of -1 and the largest `int`. Both are out of bounds.

The bounds of a string slice, as in `s[i:]`, and the sizes in `make` can also have any integer type that is no wider than `int`. The largest `int` can be a valid bound, so wider types stay rejected there.

## Checks

The oracle calls fourteen compiled Go functions with every combination of a few boundary inputs, such as -1, 1<<32 and the largest value of each type. It compares them with the evaluator, before and after a JSON round trip, and with executable and interpreted Lean, on linux/386 and linux/amd64.

The [rules benchmark](../rule-coverage.md) gains a rule about a bit set and one about a reader with an `int64` position. Vergo proves both. The [32-module benchmark](../module-coverage.md) rises from 460 to 461 accepted functions of 5,476. The 64 frozen models did not change.

With Lean 4.22.0 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestIndexTypes|Table'
```
