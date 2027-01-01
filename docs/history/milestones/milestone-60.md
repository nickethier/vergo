# Milestone 60 — Search a string for one byte
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m60_searches/probes.go) · [Rejected functions](../../../testdata/conformance/m60_searches/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m60_searches/verify/) · [Conformance suite](../../../testdata/conformance/m60_searches/suite.yaml) · [Lean definitions](../../../internal/core/Search.lean) · [Differential test](../../../internal/core/search_test.go) · [Rules](../../../cmd/vergo/prove_search_test.go)

`strings.Contains(s, "\n")`, `strings.Cut(s, "=")` and `strings.Count(s, ",")` are common in ordinary Go code. Vergo rejected them because the search at the bottom is written in assembly. It now accepts them when the text to look for is one byte.

## What Vergo trusts

Two functions of `internal/bytealg` are trusted by name. Their results are defined in [Search.lean](../../../internal/core/Search.lean):

* `IndexByteString` returns the first position of the byte, or -1.
* `CountString` returns the number of times the byte occurs.

Everything between your code and these two functions is still translated from the Go source that the build selects. Reports list the assumption under a key that ends in `.search`, once for each function that calls the assembly. On a platform where Go uses a portable version instead, such as `CountString` on linux/386, Vergo trusts that version in the same way.

This is an exception to the rule in [#78](https://github.com/nickethier/vergo/issues/78) that Vergo never replaces a function by an assumption. It covers these functions only.

## What the proofs establish

* **Multiline** is true exactly when the string contains a newline.
* **Setting** splits at the first equals sign. The key has none, and the key, the sign and the value make up the string. Without a sign, the key is the whole string. The contract covers strings shorter than 2^31 bytes.
* **Lines** returns the number of newlines.

The contracts cover linux/386 and linux/amd64.

## How it works

`strings.Index` chooses between several algorithms by the length of the text to look for. When that text is a constant, Vergo works out the conditions that depend on it and translates only the branch that runs. A callee gets a separate model for each constant. The other branches never reach the model, so a proof never depends on them.

`vergo verify` has a new automatic proof step for [rules in Go](../../rules.md). It replaces each search by what its result says about the string. For example, it proves that `strings.Cut` returns a key without the separator.

The IR has two new operations, `index-byte` and `count-byte`. The wire version is the same, and so are the 64 frozen models.

## Remaining rejections

| Probe | Use |
|---|---|
| Unknown | A text that is an input |
| Wide | A character that takes more than one byte in UTF-8 |

For these, `strings.Index` adds loops of its own around the assembly, and the limits of those loops depend on the processor. To accept them, Vergo would have to prove those loops or trust all of `strings.Index`. [Milestone 90](milestone-90.md) does the second for a constant text of two bytes or more.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 460 to 466 of 5,476. Lean confirmed that the generated model agrees with the extracted code for all six, on both platforms. The [rules benchmark](../../rule-coverage.md) does not change.

## Checks

The oracle compares 490 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include invalid UTF-8, empty strings, and strings of 15 to 71 bytes, which reach the vector instructions in the assembly. Each target has a source challenge that the frozen contract rejects. Seven true rules are proved automatically and two false ones are not.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSearches|TestSearchAssumptions'
go test -count=1 ./cmd/vergo -run 'TestConformance/m60|TestSearchRules'
```
