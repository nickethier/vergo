# Milestone 107 — Tables and map helpers
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m107_tables/probes.go) · [Rejected functions](../../../testdata/conformance/m107_tables/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m107_tables/verify/) · [Conformance suite](../../../testdata/conformance/m107_tables/suite.yaml) · [Tables](../../../internal/core/variable_tables.go) · [Map helpers](../../../internal/core/map_helpers.go) · [Differential test](../../../internal/core/map_helpers_test.go)

Much ordinary Go code decides something with a fixed table, or puts settings over default ones:

```go
var grants = map[Role][]string{"admin": {"read", "write"}, "viewer": {"read"}}

func Can(role Role, action string) bool { return slices.Contains(grants[role], action) }

func Settings(user map[string]string) map[string]string {
	out := maps.Clone(defaults)
	maps.Copy(out, user)
	return out
}

func Names(m map[string]int) []string { return slices.Sorted(maps.Keys(m)) }
```

Vergo had models of tables with numbers and strings, and of maps that a loop fills. It rejected tables with slices, and every function of package `maps`. It now follows both.

## What the proofs establish

* **Allowed** reads a table of tables. It is true for exactly the two steps in the table, for every pair of numbers.
* **Overlay** fills a new map with `maps.Copy`, twice. A key has the value from the settings if there is one, and otherwise the value from the defaults.
* **Keys** sorts the keys of a map. The result has the keys of the map and nothing else, each once and in order.

The contracts cover linux/386 and linux/amd64.

## The model

**Tables.** A lookup with a computed key becomes a lookup in a list of pairs, the same model as for a map from the caller. The list has the entries of the declaration, and each element is the list or struct from there. A table inside a table is looked up in the same way, and a struct as a key takes one step for each of its fields.

**Copies.** After `maps.Copy(to, from)` the model of `to` is the list `from ++ to`. The first pair with a key counts, so an entry of `from` hides one of `to`, as in Go.

**Keys.** `maps.Keys(m)` with `slices.Sorted` or `slices.Collect` becomes the list of the different keys of `m`, sorted or not.

**Generic functions** such as `Page[T any]` can be the entry of a proof themselves. Vergo then picks type arguments that the constraints allow, and shows them.

## Why this is sound

* **A table never changes.** Vergo follows each slice, struct and map that code reads from the variable, through local copies and through calls of generic functions with their type arguments. If any code in the package could write to it, the variable has no model. The error names the function.
* **The order of the visits does not matter, or it is part of the model.** An unsorted list of keys counts as a loop over the map. The [rules for such loops](milestone-78.md) apply: one run can visit a map from the caller once, and it cannot visit a map of its own. Only a sort of all keys, or of all elements, by their own order is free of this, because equal numbers and strings cannot be told apart. Floating-point numbers are excluded, since `0` and `-0` are tied.
* **A clone can be nil.** `maps.Clone(nil)` is nil, and a write to it panics. The model cannot tell nil from an empty map. Vergo rejects the write unless the map cannot be nil or the next statement replaces a nil clone by a new map. It also rejects such a clone in the [field of a struct](milestone-106.md) whose model says whether the map is nil.
* **A copy has its own entries.** A later write to one map does not show in the other. Maps whose elements have slices are copied only into an empty map from the caller or a table, because two maps would otherwise share those slices.

`maps.Clone` calls a function of Go's runtime that has no Go code of its own. Vergo does not translate it. It assumes that `maps.Clone` returns a new map with the same entries, or nil for nil. Reports name this assumption where a proof uses it, and the differential test compares it with real Go. The other functions of package `maps` are loops in Go, and the model says what these loops do.

## Model boundary

| Probe | Use |
|---|---|
| NilClone, NilCopy, NilLater | A write to a clone that can be nil |
| CopyArgument | `maps.Copy` to a map of the caller |
| OwnOrder, OwnTies | The order of a map that the function made |
| TwoOrders | Two lists of the keys of one map, which can have different orders |
| Floats | A sort of floating-point elements |
| ReadReturned, ReadStored, ReadAppended, ReadPassed, ReadCopied, ReadGeneric, ReadInner | A table with a slice or map that other code can write |
| Positive | `maps.DeleteFunc` |
| Sum | A loop over a table |

The last two rows are sound code without a model.

## Rules in Go

`vergo verify` proves rules about these functions by itself: who may do what, which steps an order can take, that settings win over the defaults, that a removed key is gone and the others stay, and that a list of keys is in order, has no key twice and has all keys of the map.

To prove a rule about a table with slices, Vergo splits on the entry that the key finds and then follows the loop over the few elements there.

It does not prove that the sorted keys of a map that a loop filled are complete, or that two functions that go through the same table in different ways agree. Rules about the size of a page stay unproved too, because they need facts about products of two unknown numbers.

The [rules benchmark](../../rule-coverage.md) gains the rules in [`desk_test.go`](../../../testdata/rules/shop/desk_test.go). One of them is false on purpose. A test adds six more false rules, for which Lean must not find a proof.

## Checks

The oracle compares compiled Go calls of 35 functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. Every map argument has an extra entry with a repeated key, which must not count. The rejected functions run in Go too, where the write panics, the order changes, or the table has another value afterwards. Forged IR with a wrong type in a copied map or a list of keys fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTablesOfSlices|TestMapHelper|TestMapClone|TestTableAndMapBoundary'
go test -count=1 ./cmd/vergo -run 'TestConformance$/m107|TestTableRules'
(cd testdata/conformance/m107_tables && go test -count=1 .)
```
