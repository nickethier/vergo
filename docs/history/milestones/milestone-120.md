# Milestone 120 — Prove that ParseAddr returns and ReadAll reads everything
Historical, not current behavior.

[The proofs](../../../stdlib/README.md) · [Targets](../../../stdlib/vergo.yaml) · [ParseAddr with its edits](../../../stdlib/net/netip/parse/source_test.go) · [ReadAll with its edits](../../../stdlib/io/readall/readall.go) · [Test about sort.Slice](../../../cmd/vergo/sort_source_test.go) · [Test about strconv errors](../../../cmd/vergo/num_error_source_test.go)

When Vergo cannot translate a function of Go's library, it assumes something about it, and its reports say so. This continues [milestone 114](milestone-114.md): more of these assumptions now have support that does not rest on trust alone.

## What is new

| Assumption | Support |
|---|---|
| `netip.ParseAddr`, which `url.Parse` calls, returns without a panic | A proof about Go's code with a few small edits, for texts of any length |
| `Addr.Is4` returns without a panic | A proof about Go's own code. It also shows that the answer is right |
| `io.ReadAll` on a `bytes.Reader` or `strings.Reader` returns every byte that is left, and no error | A proof about Go's code with a few small edits, for every length and position |
| `sort.Slice` and `sort.SliceStable` sort | A test that they run the same code as `slices.SortFunc` and `slices.SortStableFunc`, which are proved |
| The `Error` method of `strconv.NumError` returns | The proof of `strconv.Quote`, and a test that the rest of the method only joins texts |

The proofs hold for Go 1.26 and Go 1.27. They run every night and are required for a release. The tests take a few seconds and run on pull requests.

## Proofs about edited code

Vergo cannot read `netip.ParseAddr` and `io.ReadAll` as they are. `ParseAddr` writes to a local array through a slice, and `ReadAll` reads into the room behind the end of a slice. So two proofs are about a copy of Go's code with small changes. What makes such a copy worth something?

- A test makes the copy again from the installed Go release, with a list of exact text changes. If Go's code changes, the test fails.
- Each change comes with a reason why the code still does the same.
- Another test compares the copy with the real function, on more than half a million texts for `ParseAddr`, and on lengths around the end of each block for `ReadAll`.

Lean does not check the reasons. That is why reports still list these assumptions, and say that the proof is about changed code.

## Two functions with one source

`sort.Slice` exchanges elements through package `reflect`, which Vergo cannot read. But Go makes its code and the code of `slices.SortFunc` from one template. The new test rewrites the two things that the functions of package `slices` do with elements, comparing and exchanging, to how package `sort` does them. The result has to be the code of package `sort`, function by function. Only one helper is written in another way in the two packages, and the test knows both forms.

## Times

Vergo assumes that every `time.Time` in the input of a rule is well formed, which means that its nanoseconds are below one billion. There was nothing left to do here: the proofs of [milestone 102](milestone-102.md) already show that `Time.Add`, `Time.UTC`, `time.Unix` and `time.UnixMilli` return such a time. The assumption stays, because decoding damaged data can give another one.

## What is still assumed

- The reasons for the changes in the two edited copies.
- `unique.Make`, which `ParseAddr` calls for an address with a zone, returns.
- The debug setting that `url.Parse` reads can be read without a panic.
- `reflectlite.Swapper`, which `sort.Slice` uses, exchanges two elements.
- Nothing replaces `strconv.ErrSyntax` or `strconv.ErrRange`.
- Assembly gives the same answers as Go's own code for the same function. Tests compare them.
