# Milestone 15 — Strings and UTF-8
Historical, not current behavior.

[Roadmap](../../roadmap.md) · [Conformance suite](../../../testdata/conformance/m15_strings/) · [Testing and CI](../../testing-and-ci.md)

A Go string can contain any bytes. For example, slicing the three-byte encoding of € at byte index 1 is legal, even though the resulting suffix begins with an invalid leading byte. Vergo keeps these operations separate. Slicing checks byte offsets, and the decoder decides how to interpret the resulting bytes.

## What the proofs cover

| Target | Property |
| --- | --- |
| [Prefix](../../../testdata/conformance/m15_strings/verify/Prefix.lean) | The Boolean result is true exactly when the second list of bytes is a prefix of the first. The same proof checks Go's live `internal/stringslite.HasPrefix`. |
| [Window](../../../testdata/conformance/m15_strings/verify/Window.lean) | A legal window returns the requested bytes, including empty windows at the end. Every other pair of int bounds panics. |
| [Decode](../../../testdata/conformance/m15_strings/verify/Decode.lean) | The first valid scalar consumes one to four bytes. Empty input returns U+FFFD and width zero. Malformed or truncated input returns U+FFFD and width one. A correctly encoded U+FFFD consumes three bytes. |

The [decoder](../../../testdata/conformance/m15_strings/probes.go) is ordinary Go using length checks, indexing, masks and shifts. Its contract specifies permitted byte ranges and concatenates payload bits. The [proof](../../../testdata/conformance/m15_strings/verify/DecodeProof.lean) covers arbitrary suffixes by inspecting at most four bytes. It checks the payload identities one bit at a time using kernel reduction.

The [differential tests](../../../internal/core/string_test.go) compare the extracted decoder against `unicode/utf8.DecodeRuneInString` for all 256 leading bytes with a fixed continuation suffix, boundary scalars, malformed encodings and truncations. They also evaluate both Lean translations on a subset. The theorem covers the fixture. The standard library decoder uses package-level tables and serves as a test oracle.

## Representation and limits

- Strings retain their own IR type. The evaluator uses the byte elements of Value.Slice and copies returned data. JSON string literals use canonical lowercase hex to preserve invalid UTF-8 and embedded zeros.
- Lean receives a list of 8-bit vectors. The Go input length must fit the target's signed int. Equality compares bytes. Indexing requires `0 ≤ i < len(s)`. Slicing requires `0 ≤ lo ≤ hi ≤ len(s)`. Omitted bounds default to zero and the byte length.
- Validation requires a dominating bounds check with matching operands. The executable renderer and quoted interpreter both preserve panic behavior. A mutation test changes the executable high bound to reject a legal end position and requires agreement to fail.
- This scope covers acyclic string operations with int indices, equality and inequality. [Milestone 33](milestone-33.md) extends this model with concatenation, lexical ordering, read-only byte conversions and range over runes.

## Replay

Run from the repository root with Lean on PATH.

```sh
go test -count=1 ./internal/core -run 'TestString|TestControlAgreementMutants/exclusive_string'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m15_strings$|TestAuthorStringDomain'
go test -count=1 -tags=stdlib ./cmd/vergo -run '^TestStdlibStringPrefix$'
```

The conformance suite challenges equal-length prefixes, a dropped lower bound, the first surrogate encoding and incorrect consumption of a truncated four-byte sequence.
