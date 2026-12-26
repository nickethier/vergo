# Milestone 99 — Maps that a function builds

[Go functions](../../testdata/conformance/m99_built_maps/probes.go) · [Rejected functions](../../testdata/conformance/m99_built_maps/rejected.go) · [Contracts and proofs](../../testdata/conformance/m99_built_maps/verify/) · [Conformance suite](../../testdata/conformance/m99_built_maps/suite.yaml) · [Lowering](../../internal/core/built_maps.go) · [Differential test](../../internal/core/built_maps_test.go)

Most Go code that makes a map fills it in a loop:

```go
func Count(xs []string) map[string]int {
	counts := map[string]int{}
	for _, x := range xs {
		counts[x]++
	}
	return counts
}

func Dedup(xs []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	return out
}
```

Vergo rejected both, because a [local map](milestone-34.md) could not grow in a loop unless the code read one fixed key, and no function could return a map. Now a function can fill, read, `delete` from and `clear` a map of its own anywhere, and return it. It can also return a map that it got as an argument.

## What the proofs establish

* **Count** has exactly the strings of the list as its keys, each with the number of times that it occurs.
* **Dedup** returns no string twice, and has the same strings as its argument.
* **Open** has the names that came after the last empty one and did not leave. It uses `clear` in one loop and `delete` in another.

The contracts cover linux/386 and linux/amd64.

## The model

The model of a map is a list of pairs of a key and an element, as for a [map argument](milestone-66.md). A lookup takes the first pair with the key.

* A write puts a pair in front. Older pairs with that key stay in the list, but no lookup gets to them.
* `delete` takes out every pair with the key. This is the one new operation of the IR, `map-delete`. The validator checks the types of the map and the key.
* `clear` starts again with the empty list.
* `len` counts distinct keys.

A loop keeps the list from one pass to the next, like a number or a string.

A contract should say what a lookup in the result gives, or which keys it has. The list itself has the order of the writes and can repeat a key, so two lists can stand for the same map.

Keys are numbers, Booleans and strings, and elements are those or structs of them.

<!-- Grouping: maps whose elements are slices, as in m[k] = append(m[k], x). To be added. -->

## Why a list is enough

A list has no identity, but a Go map does. After `b := a`, a write to `a` shows in `b`. The model gives the new list only to the name that the code writes to, so it is right only if no other name can read the map afterwards. Vergo checks this in the function that makes the map:

**One writer.** Only the function that made a map can write to it, and only through the variable that got it from `make` or a literal. A write to an argument, to the result of a call, to a field or to a variable that is one of two maps is rejected.

**No write after a second name.** A map can get another name when the function returns it, converts it, puts it in a struct or an interface, or chooses between two maps. A call can also return it, alone, as one of several results or in a struct. No write to the map can come after any of these, also not in a later pass of the same loop.

**Passing it on.** A function that only reads the map can get it between two writes, because it cannot keep it.

The order needs its own check. Go picks a new order for every loop over a map, and the list has the order of the writes. A loop over a map that a function made or that a call returned is therefore rejected, also if the loop is in a function that gets the map. A loop over a map argument is allowed [once per run](milestone-78.md), and can fill another map, as in **Merge**.

The report states what the model leaves out: the order of the entries, whether the result is one of the arguments, and whether it is nil or empty.

<!-- Rules: which rules vergo verify proves by itself about these functions. To be added. -->

## Remaining rejections

| Probe | Why |
|---|---|
| AfterCall, AfterPick, AfterGeneric, AfterPair, AfterWrap, AfterSelf, AfterValue, AfterCallInLoop | A write after a call that can return the map |
| InStruct, InStructLoop, InInterface, InMethodValue, InList, Converted | A write after something else holds the map |
| ThroughStruct, InCopy, Raised, Config.Raise | A write to a map in a field |
| Chosen, WrittenChoice, Previous, Restarted, Swapped | A write after or through a variable that is one of several maps |
| Captured, Deferred, Cleared, Address | A write in a closure or a deferred call, or through a pointer |
| Write, Remove, Empty, WriteCopy, WriteResult | A write to a map of the caller, or to one that a call returned |
| FirstOwn, FirstInCall, FirstResult | The order of a map that the function made |
| SameFirst, MergeSelf | Two loops over one map, which can have different orders |
| NilResult, NilSame, Lazy | The model cannot tell a nil map from an empty one |
| ByTeam, ByAge | Elements that are maps, and keys that can be NaN |
| Clone | `maps.Clone`, which has no Go body |
| Allowed, Together, Most | A map from a function with a loop that goes on to another call, two such calls, or such a call in a function with a loop |

The last two rows are sound code without a model.

This milestone also accepts five functions that earlier ones rejected, in the suites of Milestones [34](milestone-34.md), [61](milestone-61.md) and [66](milestone-66.md).

## Checks

The oracle compares 28 compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. A map in a result is compared by its lookups and the number of its keys. Every map argument has an extra entry with a repeated key, which must not count. The rejected functions run in Go too, where the write shows under the second name and the order of a loop changes. Forged IR with a wrong map or key type in `map-delete` fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestBuiltMap
go test -count=1 ./cmd/vergo -run 'TestConformance$/m99'
(cd testdata/conformance/m99_built_maps && go test -count=1 .)
```
