# Milestone 90 — Search a string for a longer text
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m90_texts/probes.go) · [Rejected functions](../../../testdata/conformance/m90_texts/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m90_texts/verify/) · [Conformance suite](../../../testdata/conformance/m90_texts/suite.yaml) · [Lean definition](../../../internal/core/TextSearch.lean) · [Differential test](../../../internal/core/search_test.go) · [Rules](../../../cmd/vergo/prove_search_test.go)

`strings.Contains(url, "://")`, `strings.Cut(line, ", ")`, `strings.Split(line, ", ")` and `strings.Count(s, "\r\n")` now work. [Milestone 60](milestone-60.md) covered a text of one byte only. The text must still be a constant.

## What Vergo trusts

`strings.Index` chooses between several algorithms by the processor and the length of both strings, and some of them are written in assembly. Vergo does not translate it for a text of two or more bytes. It assumes that the result is the first position of the text, or -1. The definition is in [TextSearch.lean](../../../internal/core/TextSearch.lean).

Vergo's owner approved this as a named assumption. Reports list it under a key that ends in `.strings.Index`, once for each function that makes such a search. The assumption covers `strings.Index` only. `Contains`, `Cut`, `Count`, `Split` and your own code around it are still translated from Go source. A search for one byte keeps its narrower assumption.

## What the proofs establish

* **Absolute** is true exactly when the string contains `://`.
* **Scheme** splits at the first `://`. The scheme has none, and the scheme, the separator and the rest make up the string. Without a separator, the scheme is the whole string. The contract covers strings shorter than 2^31 bytes.

The contracts cover linux/386 and linux/amd64.

## How it works

The IR has one new operation, `index-text`. Its second argument must be a constant of two or more bytes, and validation checks that for restored IR too. The wire version is the same, and so are the 64 frozen models.

`vergo verify` replaces each search by what its result says about the string, as it does for one byte. For example, it proves that what comes before `://` never contains `://`.

## Remaining rejections

| Probe | Use |
|---|---|
| Unknown, head | A text that is an input. A function that passes a constant to `head` is accepted |
| Rune | `strings.ContainsRune` with a character that takes more than one byte. `strings.Contains` with the same character as a text is accepted |
| Replaced | `strings.ReplaceAll`, which builds a new string |

Searches from the end, such as `strings.LastIndex`, do not use this assumption.

## Effect on the benchmarks

The number of accepted functions on the [32-module benchmark](../../module-coverage.md) rises from 774 to 775 of 5,476. This search was one of the blockers of about 145 functions, and nearly all of them have others, mostly pointers and fields of unsupported types. The [rules benchmark](../../rule-coverage.md) has a new rule about the scheme of a link, which is proved.

## Checks

The oracle compares 1,036 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include strings around the sizes of vector registers and many starts of a match that do not continue, because Go changes its algorithm there. A separate test compares `strings.Index` with the definition on all pairs of short strings of two letters, and on texts of up to 100 bytes in strings of up to 500. Each target has a source challenge that the frozen contract rejects. Eight true rules are proved automatically and two false ones are not.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestTextSearch'
go test -count=1 ./cmd/vergo -run 'TestConformance/m90|TestTextSearchRules'
```
