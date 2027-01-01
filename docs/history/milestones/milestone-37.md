# Milestone 37 — Composite specialization
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Go algorithms](../../../testdata/conformance/m37_composites/probes.go) · [Contracts and proofs](../../../testdata/conformance/m37_composites/verify/) · [Conformance suite](../../../testdata/conformance/m37_composites/suite.yaml)

## Selecting concrete composites

A selector can supply a fixed array or an instantiated package type as an argument. Run these examples from the conformance module with the Vergo CLI on PATH.

```sh
vergo emit -profile auto -pkg . -func 'Dot[[2]uint16,uint16]'
vergo emit -profile auto -pkg . -func 'Dot[Block[uint16],uint16]'
```

Both instances use the same array representation and the same Lean proof. The first records an unnamed array. The second records the package-qualified declaration of Block and its element type. The IR and the rendering receipt retain those ordered identities through JSON replay.

The [selector](../../../internal/selector/selector.go) splits arguments at the current bracket depth. Use canonical decimal lengths, unqualified names and complete type lists. Go resolves names and checks each constraint. [Milestone 19](milestone-19.md) defaults for bare names are unchanged. Scan consequently rejects the default instances of Dot and Norm while admitting Energy.

## Why substitution matters

Energy combines two squared norms. Each Norm forwards its own Block[T] to Dot. Vergo substitutes the caller's type arguments inside the named type and re-instantiates the declaration before lowering its element operations. The byte products and sum wrap at 8 bits, and the word products and sum wrap at 16 bits. Only then does Energy widen the two results to 32 bits. For example, blocks [16, 0] and [256, 0] return zero.

The two concrete branches keep separate callee trees. Their Lean contracts quantify over all inputs. The [native oracle](../../../testdata/conformance/m37_composites/native_test.go) additionally compares twelve inputs per architecture against fresh and serialized IR and both Lean definitions. Source mutations exchange a lane or replace multiplication with addition. A separate renderer mutation changes the executable product while keeping its quotation fixed.

## Boundaries and replay

Array arguments use the existing [typed collection](milestone-14.md) widths and size limit. The concrete body must already fit a supported representation. Generic receiver methods, imported qualifiers, array length expressions, pointer arguments to specialized types and arbitrary nested storage remain outside this extension. The Phantom probe rejects a forwarded Tagged[*T] even though the parameter is absent from its array layout. Dropping it would leave an unresolved identity in the receipt.

Go type checking and SSA substitution remain trusted. Replay on the [supported toolchains](../../testing-and-ci.md) with Lean and linux/386 execution available.

```sh
go test -count=1 ./internal/selector ./internal/core -run 'TestComposite|TestSpecializ|TestAgreementMutants/dot-product'
go test -count=1 ./cmd/vergo -run TestConformance/m37
```
