# Milestone 113 — Prove slices.SortFunc, strings.Index and strconv.Itoa
Historical, not current behavior.

[The proofs](../../../stdlib/README.md) · [Targets](../../../stdlib/vergo.yaml) · [Lemmas about keys](../../../internal/contracts/SortKey.lean) · [Lemmas about digits](../../../internal/contracts/DecimalText.lean) · [Mutation test](../../../cmd/vergo/sort_func_test.go)

Vergo's reports name what they assume about Go's library. [Milestone 112](milestone-112.md) started to replace such trust with proofs of Go's own code. This milestone reviews all the assumptions and proves the ones that Vergo can translate today. All proofs hold for Go 1.26 and Go 1.27, run every night, and are required for a release.

## What is proved

| Function | What the proof says | Where the code runs |
|---|---|---|
| `slices.SortFunc` | It always ends, keeps the elements and puts them in the order of the comparison | Everywhere |
| `strconv.Itoa` | It always returns the decimal text of the number | Everywhere |
| `errors.New` | It never returns nil | Everywhere |
| `strings.Index` | It returns the first position of a text of any length, or -1 | Processors without assembly for it, such as riscv64 and 32-bit x86 |
| Counting a byte in a string | The number is right | WebAssembly, 32-bit x86 and a few others |
| Finding a byte in a string | It returns the first position, or -1 | Plan 9 on amd64 |

For the last three, the rule is the definition that Vergo puts in place of the function when your code calls it. The contract imports that definition, so the proof and the assumption cannot drift apart.

## Sorting any type

The proof for `slices.Sort` was about lists of `uint64`, in which equal elements are identical. `slices.SortFunc` takes any type and any comparison, so elements that differ can compare as equal.

The new proof uses `uint64` elements and compares only their upper halves. It reuses every lemma about sorting `uint64`, applied to the list of upper halves, while the statements about which elements are in the result are about the whole numbers. [The page of the proofs](../../../stdlib/README.md#sorting-other-types) explains why this one case covers all types and all consistent comparisons. That last step is an argument for people, which Lean does not check.

## Searching for a text

`strings.Index` looks for the first byte of the text, and compares the rest there. After too many false starts it switches to the Rabin-Karp method. This one computes a hash of each part of the string from the hash of the part before, and compares the text only where the hashes are equal. The proof shows that a part equal to the text always has its hash, also when the 32-bit arithmetic wraps around. So the search misses nothing, and the comparison rules out wrong hits.

## Digits

Rules in Go already used a proof of what `strconv.Itoa` returns, on 64-bit processors. It is now a module that both kinds of proof share, and it covers 32-bit processors too.

## What is still assumed

- Where Go uses assembly to search a string, the assembly gives the same answers as the Go code. Tests compare them. On amd64 and arm64, `strings.Index` also takes a path that these proofs do not cover.
- `slices.SortStableFunc` and the functions of package `sort`. Stable sorting merges blocks, which needs a proof of its own. `sort.Slice` swaps elements through package `reflect`.
- The text of a `strconv.NumError`. Its code quotes the input, and Vergo cannot translate that yet.
- `fmt.Sprintf` and `fmt.Errorf`, which look at the types of their arguments while they run.

The other assumptions are not about Go's library, but about your code, its callers or the processor.
