# Milestone 112 — Proofs about Go's own library
Historical, not current behavior.

[The proofs](../../../stdlib/README.md) · [Targets](../../../stdlib/vergo.yaml) · [Lemmas about whole numbers](../../../internal/contracts/FloatWhole.lean) · [Lemmas about Floor and Ceil](../../../internal/contracts/FloatStep.lean) · [Comparison with assembly](../../../internal/core/float_bits_test.go) · [Nightly job](../../../.github/workflows/stdlib.yml)

A Vergo report names what it assumes. Some assumptions are about Go's own library, for example that `slices.Sort` sorts. Vergo can check much of that library itself, and the proofs for 32 targets already existed, spread over `examples` and the tests. This milestone gives them one home, adds `math.Floor`, `math.Ceil` and `math.Trunc`, and requires all of them for a release.

## One place

`stdlib` is a module with a `vergo.yaml`, like any project that uses Vergo. Its directories follow the import paths of Go, so the proof for `net/netip` is in `stdlib/net/netip`. `vergo verify` checks everything with the Go release that is active. Before, a proof was a pair of files that a test or a long command had to put together.

The module has no Go code and is separate from Vergo's own, so programs that import Vergo do not download it.

## Rounding to whole numbers

For every `float64` x, the proofs show:

| Function | Result |
|---|---|
| `math.Floor` | The largest whole number that is not above x |
| `math.Ceil` | The smallest whole number that is not below x |
| `math.Trunc` | x without its fraction |

The result has the sign of x, so `math.Ceil(-0.5)` is negative zero. Infinities and NaN stay as they are. Together this fixes every bit of the result.

The rule compares exact numbers. Every finite `float64` is a whole multiple of 2^-1074, so the rule for Floor is a division of integers that rounds down. `Trunc` clears the bits below the point, and the proof relates the mask to that division. `Floor` then subtracts 1 from a negative number with a fraction. The proof shows that this sum never needs rounding, because a number with a fraction is below 2^52.

On most processors Go uses assembly for these three, which Vergo cannot read. The proofs are about the Go code that runs where no assembly exists, and use a 64-bit and a 32-bit processor of that kind. One assumption is left: that the assembly gives the same answers. A test compares the two for thousands of numbers. To name other processors for these targets, a target in `vergo.yaml` can now have `platforms` of its own.

## Bits beside arithmetic

Vergo does not say which NaN a sum returns, because that depends on the processor. It therefore rejected every function that both calculates and reads the bits of a number, and `math.Floor` does both. It now looks at which number is read:

- The bits of an input are known, also after `-x` and in a function that the code calls. Reading them is allowed.
- The bits of a result are not. Reading them is still rejected, also in a function that gets the result, in a loop and in the comparison of a sort.
- Replacing the sign of a result, as `math.Copysign` does, is allowed, because a NaN stays a NaN.

So `math.Modf` and functions like it now have a model on processors where Go has no assembly for them.

## When the proofs run

All proofs in `stdlib`, and the tests that break the library's code and require Lean to notice, now run every night on both Go releases that Vergo supports. A release needs a nightly run that passes on its commit, so it needs all of these proofs. Before, the newest release ran on every pull request and only some checks ran on the other one at night.

A pull request runs them only if it changes the proofs. That makes other pull requests and the runs on main faster, by about a tenth of the work of the Lean tests. The price is that a change to the prover can break one of these proofs and merge, and the next night shows it.

## What is still assumed

- The assembly for the three functions gives the same answers as the Go code.
- The proof for `slices.Sort` covers `uint64` elements. Other element types and `slices.SortFunc` are assumed to sort correctly.
- Go rounds the result of `+` and `-` in the standard way.
