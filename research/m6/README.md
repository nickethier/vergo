# Frozen standard-library models

[models.sha256](models.sha256) pins the Lean text that `vergo emit` produces for 42 standard-library entry points on linux/386 and linux/amd64. Every pull request and the nightly run emit all 64 models again with Go 1.26.12 and compare them with [compare.py](compare.py).

```sh
go build -o /tmp/vergo ./cmd/vergo
python3 -B research/m6/compare.py /tmp/vergo
```

A mismatch means the compiler now writes a different model. It does not say whether the new model is right. Before changing a digest:

1. Find the commit that changed the model and read the difference in the emitted text.
2. Check the target's proof on both widths. `go test -tags=stdlib ./cmd/vergo` covers every target here.
3. Compare the model with native Go if its executable definitions changed.
4. Add a row below, in the pull request that changes the model.

## Reviewed changes

Each change affected the same targets on both widths.

| Change | Targets | What changed in the emitted model |
|---|---|---|
| [#26](https://github.com/nickethier/vergo/pull/26) | `choosePivotOrdered` | Integer arithmetic wraps as in Go. The first version returned `none` on overflow. |
| [#28](https://github.com/nickethier/vergo/pull/28) | `choosePivotOrdered` | The agreement proof ends with `rfl`. Definitions are unchanged. |
| [#94](https://github.com/nickethier/vergo/pull/94) | `slices.Contains`, `choosePivotOrdered` | `indexLimit` is an `Int`, and `x + 1` is written `1 + x`. |
| [#96](https://github.com/nickethier/vergo/pull/96) | `bits.Add64` | The certificate uses the `Vergo.Integer` instructions. |
| [#149](https://github.com/nickethier/vergo/pull/149) | `image.Point` methods, `mask6`, `bitsClearedFrom`, `bitsSetFrom`, `Prefix.Contains`, `Prefix.Overlaps` | Parentheses and the spelling of `BitVec.toInt`. |
| [#152](https://github.com/nickethier/vergo/pull/152) | `breakPatternsOrdered`, `pdqsortOrdered`, `slices.Sort` | Certificates of nested helpers use the `Vergo.Integer` instructions. |
| [#168](https://github.com/nickethier/vergo/pull/168) | All `image` and `net/netip` targets, `choosePivotOrdered` | Inputs are named after the Go parameters. |
