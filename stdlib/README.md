# Proofs about Go's own library

These are rules for functions of Go's standard library, with proofs that the functions follow them. They are about the source in the Go release that you have installed, not about a copy of it. When your code calls one of these functions, the proof is a reason to trust it.

## Check them

Run these commands from the root of this repository. You need Go and Lean 4.22.0.

```sh
go build -o /tmp/vergo ./cmd/vergo
sh scripts/verify-stdlib.sh /tmp/vergo         # everything, about 5 minutes
cd stdlib && /tmp/vergo verify math-floor      # one target
```

To check another Go release, set `GOTOOLCHAIN`, as in `GOTOOLCHAIN=go1.26.12`.

This does not run on every pull request, because it takes too long. It runs every night on both Go releases that Vergo supports, and on pull requests that change this directory. A [release](../docs/releasing.md) needs a nightly run that passes on its commit, so no release goes out with a broken proof.

## What is proved

[vergo.yaml](vergo.yaml) lists every target with its files. A target is one function, or several methods in any order. Unless the table says otherwise, a proof covers every input that a Go program can pass, on 64-bit and 32-bit processors.

| Package | Target | What the proof says |
|---|---|---|
| `cmp` | `cmp-compare` | `Compare` returns -1, 0 or 1 as `uint64` numbers are ordered |
| | `cmp-less` | `Less` is the order of `uint64` numbers |
| `encoding/binary` | `binary-little16`, `binary-little32`, `binary-little64` | Reading a number puts the first byte last, and panics if there are too few bytes |
| | `binary-big16`, `binary-big32`, `binary-big64` | The same with the first byte first |
| `image` | `image-point` | Any sequence of `Point.Add`, `Sub` and `Mul` gives the exact result, reduced to the size of an `int` |
| | `image-rectangle` | `Canon` sorts the corners, `Intersect` has exactly the common points, and `Union` is the smallest rectangle that holds both |
| `math` | `math-floor` | `Floor` returns the largest whole number that is not above x, with the sign of x. Infinities and NaN stay as they are |
| | `math-ceil` | `Ceil` returns the smallest whole number that is not below x, in the same way |
| | `math-trunc` | `Trunc` drops the fraction, in the same way |
| `math/bits` | `bits-add64` | `Add64` returns the exact sum and carry, if the carry that it gets is 0 or 1 |
| `net/netip` | `netip-addr` | `Addr.Next` and `Addr.Prev` step through all addresses and stop at both ends |
| | `netip-contains` | `Prefix.Contains` compares exactly the bits of the prefix, for well-formed values |
| | `netip-overlaps` | `Prefix.Overlaps` is true exactly if some address is in both, for well-formed values |
| | `netip-mask6`, `netip-bits-cleared`, `netip-bits-set` | These helpers set or clear exactly the right bits |
| | `netip-uint128` | Any sequence of the operations on `uint128` matches 128-bit numbers |
| `slices` | `slices-sort` | `Sort` always ends, and returns the same `uint64` numbers in order |
| | `slices-is-sorted` | `IsSorted` is true exactly for lists of `uint64` in order |
| | `slices-binary-search` | `BinarySearch` finds the first place for a number in a sorted `[]uint64` |
| | `slices-reverse` | `Reverse` reverses a `[]uint64` |
| | `slices-compare`, `slices-contains`, `slices-equal`, `slices-index`, `slices-max`, `slices-min` | Each matches its definition on lists of `uint64` |
| `strings` | `strings-cut-prefix`, `strings-cut-suffix` | `CutPrefix` and `CutSuffix` return the rest and whether the affix was there |
| `unicode/utf16` | `utf16-is-surrogate` | `IsSurrogate` is true exactly for U+D800 to U+DFFF |
| `unicode/utf8` | `utf8-valid-rune` | `ValidRune` is true exactly for the code points that UTF-8 can hold |

`time/source.lean` is different. When a rule uses `time.Time`, Vergo replaces the functions of package `time` by [short definitions](../docs/milestones/milestone-102.md), and this file proves that the source computes the same. `TestTimeSource` checks it on every pull request. `math/round.lean` does the same for `math.Round`, with `TestRoundSource`.

## Functions written in assembly

A proof is about Go code. On most processors Go computes `math.Floor`, `math.Ceil` and `math.Trunc` in assembly instead, or with a single instruction, which Vergo cannot read. The Go code runs on processors for which there is no assembly. That is why these three targets name `linux/mips64le`, which has a 64-bit `uint`, and `linux/arm`, which has a 32-bit one.

So the proofs show that the Go code is right, and one assumption is left: that the assembly gives the same answers. `TestWholeNumbersMatchAssembly` compares the two on thousands of numbers.

They also assume that a processor [rounds the result of `+` and `-`](../docs/milestones/milestone-72.md) in the standard way.

## Add a proof

1. Put the rule and the proof in the directory of the package, such as `stdlib/net/netip/`.
2. Add a target to `vergo.yaml`. For a function that has no Go code on common processors, add `platforms` to the target.
3. Add a row to the table above. A test requires it.
4. Run `vergo verify NAME` here with both Go releases.

A new Go release can change a function. If its proof then fails, compare the source of the two releases first. The rule should stay as it is, because Go promises the same behavior.
