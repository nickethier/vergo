# Milestone 99 — Maps that a function builds
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m99_built_maps/probes.go) · [Rejected functions](../../../testdata/conformance/m99_built_maps/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m99_built_maps/verify/) · [Conformance suite](../../../testdata/conformance/m99_built_maps/suite.yaml) · [Lowering](../../../internal/core/built_maps.go) · [Slices in maps](../../../internal/core/map_slices.go) · [Differential test](../../../internal/core/built_maps_test.go)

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

Keys are numbers, Booleans and strings. Elements are those, structs or slices.

## Grouping

A map can hold slices, which is how Go code groups things:

```go
func Group(users []User) map[string][]User {
	groups := map[string][]User{}
	for _, u := range users {
		groups[u.Team] = append(groups[u.Team], u)
	}
	return groups
}
```

Each element is a list, and the append writes a longer list for the key. A list has no memory behind it, but a Go slice does. Two slices can have the same memory, and an append to one can then write to the other. So Vergo accepts an append to an element only if nothing else can reach that memory:

* The function made the map, and no slice with spare capacity went into it from elsewhere. An append to a slice without spare capacity copies it.
* The result of the append goes back under the same key, before the next append to an element and before the loop goes on. Two keys can be equal, so this holds for all keys together.
* If appends extend the elements of two maps, a result goes into only one of them.
* A slice that the code read from a map is only for reading. No append or store can go to it, also after a call returned it.

A map that holds other slices is fine as long as no append extends its elements. The slices must not be overwritten while the map is in use, also if they are in a struct in the map.

Another function can read the groups, as in **Oldest** and **SumOf**. The validator checks these rules again on the IR.

## Map literals

`map[string]string{name: "8080", "port": "80"}` has two entries for one key if `name` is `"port"`. The language does not say which one counts. The Go compiler adds the constant entries first, so `"8080"` stays, and the order in the source would leave `"80"`.

Vergo rejects a literal with a computed key before a constant one. With the constant keys first, as in **Defaults**, both orders are the same. This check also covers the local maps of [Milestone 34](milestone-34.md) and the map arguments of [Milestone 66](milestone-66.md).

## Why a list is enough

A list has no identity, but a Go map does. After `b := a`, a write to `a` shows in `b`. The model gives the new list only to the name that the code writes to, so it is right only if no other name can read the map afterwards. Vergo checks this in the function that makes the map:

**One writer.** Only the function that made a map can write to it, and only through the variable that got it from `make` or a literal. A write to an argument, to the result of a call, to a field or to a variable that is one of two maps is rejected.

**No write after a second name.** A map can get another name when the function returns it, converts it, puts it in a struct or an interface, or chooses between two maps. A call can also return it, alone, as one of several results or in a struct. No write to the map can come after any of these, also not in a later pass of the same loop.

**Passing it on.** A function that only reads the map can get it between two writes, because it cannot keep it.

**A new map in each pass.** A map that the loop makes can go into a struct in that pass. The next pass makes another map, so its writes do not count.

The order needs its own check. Go picks a new order for every loop over a map, and the list has the order of the writes. A loop over a map that a function made or that a call returned is therefore rejected, also if the loop is in a function that gets the map. A loop over a map argument is allowed [once per run](milestone-78.md), and can fill another map, as in **Merge**.

The report states what the model leaves out: the order of the entries, whether the result is one of the arguments, and whether it is nil or empty.

## Rules

`vergo verify` proves rules about these functions by itself, in up to about a minute each:

* The count for a key is the number of matching elements, as a loop in the rule counts them, and there is a key for each element and no other.
* A list without duplicates repeats nothing and keeps everything.
* What one list has and another lacks is in the first and not in the second.
* The last write for a key wins, and settings win over the defaults that they are merged with.
* The elements in a group belong there, and each group has as many elements as the list has for that key.

The prover learns what is true of a map after each pass: which keys it has, what holds for each pair, and how a count relates to the part of the list that is done. The [proof library](../../../cmd/vergo/rule_maps.lean) has the facts about maps.

It does not prove rules about sums per key, such as `units[s.SKU] += s.Units`, about counts that go down, or about code that keeps positions in a group and later uses them as indexes into the list.

### Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gets seven functions and 13 rules in [`baskets_test.go`](../../../testdata/rules/shop/baskets_test.go). Vergo proves 11 of them. One is false on purpose, and one is about a sum per key and stays unproved.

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
| SameFirst | Two loops over one map, which can have different orders |
| NilResult, NilSame, Lazy | The model cannot tell a nil map from an empty one |
| SharedRoom, TwoMaps | One slice under two keys or in two maps, with an append to each |
| NotStored | An append to an element that does not go back into the map |
| Taken, SameGroup | An append to a slice that came out of a map |
| StoreElement | A store to an element of a slice in a map |
| AppendArgument | An append to a slice in a map of the caller |
| Overwritten | A slice that changes after a map holds it |
| Overridden | A map literal with a computed key before a constant one |
| ByTeam, ByAge | Elements that are maps, and keys that can be NaN |

The last row is sound code without a model. [Milestone 107](milestone-107.md) adds `maps.Clone`, and with it the function **Clone**.

A map from a function with a loop can go on to another call, as in **Allowed**. A function can make several such calls, as in **Together**, or have a loop of its own, as in **Most**. A method that writes to its receiver can fill, read and return maps too, as in **Present**.

This milestone also accepts functions that earlier ones rejected, in the suites of Milestones [34](milestone-34.md), [61](milestone-61.md) and [66](milestone-66.md).

## Checks

The oracle compares compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. A map in a result is compared by its lookups and the number of its keys. Every map argument has an extra entry with a repeated key, which must not count. The rejected functions run in Go too, where the write shows under the second name or in the other slice, and the order of a loop changes. Forged IR with a wrong map or key type in `map-delete` fails validation, and so does IR that breaks a rule about slices in maps. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestBuiltMap|TestMapSlice'
go test -count=1 ./cmd/vergo -run 'TestConformance$/m99'
go test -count=1 ./cmd/vergo -run 'TestBuiltMapRules|TestCollectedListRules|TestGroupRules'
(cd testdata/conformance/m99_built_maps && go test -count=1 .)
```
