# Milestone 19 — Generic specialization
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Targets](../../../testdata/conformance/m19_specialization/vergo.yaml) · [Go probes](../../../testdata/conformance/m19_specialization/probes.go) · [Proofs](../../../testdata/conformance/m19_specialization/verify/)

## Selecting an instance

Give the complete Go type argument list in the function selector. Quote it in the shell. For example, run the following from the repository root.

```sh
go run ./cmd/vergo emit -profile auto -pkg slices -func 'Index[[]uint16,uint16]'
```

In a manifest, give each instance its own target name. The conformance suite uses `func: "At[Words,Word]"` and `func: "At[[]Octet,Octet]"` with the same proof script and different contracts. The same selector syntax works in `add` and `explain`.

The selector accepts package-scope and predeclared type names, `[]T` and `map[K]V` with identifier components. [Milestone 37](milestone-37.md) extends this grammar to fixed arrays and instantiated package types. Go type checking enforces the constraint of each parameter. Supply all arguments in declaration order. Imported qualifiers, partially specified type lists and generic receiver types are outside this syntax. An unqualified function without brackets keeps the existing defaults of `uint64` for one type parameter or `[]uint64, uint64` for two. Scan tries those defaults once. A declaration that rejects them can still be verified by explicit selection.

## Calls and evidence

The [loader](../../../internal/core/load.go) checks each instantiation with Go's type checker and substitutes the concrete types into the SSA origin. Direct calls use the SSA instance as the per-caller cache key. Forwarded parameters resolve in the caller's environment. This allows two calls to the same declaration with different arithmetic widths in one graph. Recursive calls must keep the same type arguments and satisfy the existing recursion restrictions.

Both serialized IR and render interfaces carry ordered `type_args` for the root and each specialized callee. Defined type names include their package paths. The IR digest therefore distinguishes `Octet` from `Code`, even though both lower to uint8. A target's receipt also retains its selected function string and platform.

## Checks and limits

| Probe | Checked property |
| --- | --- |
| At | The byte and word instances return the indexed element on valid indices and panic otherwise. |
| Mixed | A forwarded helper doubles the first operand modulo 256 before widening, and doubles the second modulo 65536. |
| Lookup | Two instances distinguish missing keys and stored zero values and preserve both snapshots, including nil and alias cases. |
| SameWidth and Find | Native Go and the evaluator agree on distinct named byte types and a word-slice search. |

Each specialized body must fit an existing translation boundary. The [map model](milestone-18.md) now admits Boolean keys with uint16 or uint64 payloads, including defined types. Two map inputs must use the same payload width. The snapshot schema, zero on a miss and arithmetic all use that width. For later support of branches and direct scalar calls, see [Milestone 24](milestone-24.md).

Run the native oracle and the Lean conformance checks on linux/386 and linux/amd64 with the following commands.

```sh
go test -count=1 ./internal/core -run TestSpecializ
go test -count=1 ./cmd/vergo -run TestConformance/m19
```

The mutation challenges shift an index by one and change addition in the nested helper to subtraction. Each has a native witness. The mutated translation must validate, the original evidence must become stale and the frozen proof must fail.
