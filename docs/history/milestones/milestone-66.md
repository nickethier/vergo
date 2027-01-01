# Milestone 66 — Map arguments that a function only reads
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m66_maps/probes.go) · [Rejected functions](../../../testdata/conformance/m66_maps/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m66_maps/verify/) · [Conformance suite](../../../testdata/conformance/m66_maps/suite.yaml) · [Lowering](../../../internal/core/local_maps.go) · [Differential test](../../../internal/core/map_inputs_test.go)

Configuration, permissions and lookup tables often reach a function as a map, as in `env["DEV"] == "1"`. Vergo rejected nearly every function with a map parameter. Now a function or a [Go rule](../../rules.md) can read any map from its caller, and `vergo try` can make maps as inputs.

## What the proofs establish

* **FromEnv** reads two fixed keys. A port that is set to the empty string stays empty, and a missing one becomes `8080`.
* **Get** tells a missing key from one with the value zero.
* **Set.Has** is true exactly for the keys of the set.
* **Can** computes its key, which wraps to eight bits before the lookup. A nil map grants nothing.
* **Size** is zero only for a map without keys.
* **All** looks up a key on each visit of a loop and stops at a first name that the map lacks.
* **Defaults** builds a map and passes it on. The last write to a key counts.

The contracts cover linux/386 and linux/amd64.

## The model

A map is a list of pairs of a key and an element. A lookup takes the first pair with an equal key, and gives the zero value if there is none. Every Go map has such a list, so a proof about all lists covers all maps. `len` counts distinct keys, because a list could repeat one.

Three IR operations express this: `map-get`, `map-has` and `map-entry`, which adds a pair. The validator checks that the key, the element and the map have matching types.

Keys are numbers, Booleans and strings, where Go's `==` is equality in Lean. Elements can also be structs. Floating-point keys stay out, because NaN does not equal itself.

A nil map and an empty one behave alike, except in a comparison with nil. The model has one value for both, so that comparison is rejected for a map from the caller.

A map that a function makes keeps its [older model](milestone-34.md), a history of writes. When the function passes the map to a call, the history becomes the list, with the newest write first. The callee can only read it. A history with a deletion is rejected at that point.

Methods of a named map type take the map as an ordinary argument. The same now holds for a named slice of strings, Booleans or structs, as in **Params.ByName**. Only named slices of numbers worked before.

A loop can pass a map to a function on every visit, as **Set.Known** and **Largest** do. The call only computes a value, so it needs no fuel of its own.

## Trusted steps

The proofs assume that no other goroutine changes the map during the call. Reports say so, and they state how the model represents a map. No function in the call graph can write to it.

## Proofs and tests of Go rules

`vergo verify ./...` proves rules about such functions on its own. It splits on the result of each lookup, and connects `len` with the keys it finds. The [test](../../../cmd/vergo/prove_test.go) proves ten rules and finds three false ones, such as "the port is always `env["PORT"]`".

`vergo try` makes nil, empty and filled maps. Random letters would hardly ever hit `"DEV"`, so it draws keys and values from the strings in the code, and reuses keys within a run. A failure is reduced to a small map, such as `map[string]string{"DEV": "1"}`.

## Remaining rejections

| Probe | Why |
|---|---|
| Set1, SetThenGet, Delete, Clear | The caller would see the change |
| IsNil | The model cannot tell a nil map from an empty one |
| ByPoint, ByAny | Keys that are structs or interfaces |
| Nested | Elements that are maps |
| Deleted | A new map that lost an entry before the call |

[Milestone 99](milestone-99.md) added maps as results, as in Same and Make, and slices as elements, as in Lists.

`vergo conform` cannot make maps yet and reports such a target as incomplete.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains four rules, about permissions and settings from the environment. Vergo proves all four. It also proves `RuleRolesHasFirst`, whose method has a named slice of strings as its receiver.

On the [32-module benchmark](../../module-coverage.md), accepted functions rise by 12 of 5,476. Seven of them are methods on named slices. Library code mostly loops over its maps, stores them in struct fields or returns them. The functions that people write about their own configuration look different, which is what the new rules measure.

## Checks

The oracle compares 333 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include nil and empty maps, missing and empty keys, one map passed twice, and computed keys that wrap. Every map in the model also gets a second entry with a repeated key, which must not change the result. Forged IR with a wrong key, element or map type fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestMapInput'
go test -count=1 ./cmd/vergo -run 'TestConformance/m66|TestVerifyMapRules'
go test -count=1 ./internal/try
```
