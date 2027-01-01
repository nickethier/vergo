# Milestone 72 — Floating-point arithmetic
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m72_float_arithmetic/probes.go) · [Contracts and proofs](../../../testdata/conformance/m72_float_arithmetic/verify/) · [Conformance suite](../../../testdata/conformance/m72_float_arithmetic/suite.yaml) · [Differential test](../../../internal/core/floats_test.go) · [Lean definitions](../../../internal/core/FloatArith.lean) · [Facts for rules](../../../cmd/vergo/rule_float.lean)

Vergo modeled [floating-point values and their comparisons](milestone-71.md), but it rejected a function that adds two prices. It now models `+`, `-`, `*` and `/` on `float32` and `float64`, and conversions from and to these types, and `vergo verify` can prove rules about the results.

## What the proofs establish

* **Discount** (`price - price*rate`) rounds the product and the difference separately. 10% off 0.1 is 0.09.
* **Tenths** adds 0.1 three times and gets the number after 0.3.
* **Gap** (`math.Abs(x - y)`) is the difference without its sign.
* **Account.Pay** subtracts only an amount above zero that the balance covers. A NaN changes nothing.
* **Share** returns 0 when the whole is 0 or -0. Otherwise it rounds the quotient before it multiplies by 100.
* **Cents** (`int64(price*100 + 0.5)`) returns the number without its fraction when an `int64` can hold it. 0.29 is 29 cents, although `0.29 * 100` is less than 29.
* **Total** adds the elements from left to right, for a slice of any length.

The contracts cover linux/386 and linux/amd64.

## The model

Every finite `float64` is a whole number of units of 2<sup>-1074</sup>, and every finite `float32` a whole number of units of 2<sup>-149</sup>. The model computes the exact result with whole numbers and rounds it once, to the nearest value and to an even last bit in a tie. Too large a result is infinite. The definitions are 100 lines of Lean. Lean's own `Float` is not used.

**This needs one assumption, which every report shows:** compiled Go rounds each of the four operations, and each conversion to a floating-point number, in this way. The Go specification does not say so, but both architectures have instructions or library code for it, and the differential test finds no difference.

When a result is NaN, processors choose different bits. The model always returns the same NaN, so Vergo rejects a function that calculates and also looks at the bits of a number, as in `math.Float64bits(x + y)` or `math.Signbit(x * y)`. `math.Abs` clears the sign and changes nothing else, so it is allowed.

Go may compute `x*y + z` with one rounding instead of two, also when the product and the sum are in different functions. It does so on arm64 and other processors, and on amd64 from `GOAMD64=v3`. It never does on 386 or with `GOAMD64=v1`, the default, or `v2`. Elsewhere, such as on a Mac with an Apple processor, Vergo rejects a function that has a product as well as a sum or difference. Writing `float64(x*y) + z` forbids the single rounding in Go, but Vergo does not see that conversion yet.

A conversion from an integer, or from `float64` to `float32`, rounds in the same way. `float32` to `float64` is exact. On 386, Go converts an `int64` or `uint64` to `float32` with code of its own, which does not always find the nearest number: it cuts 129565152895264 off instead of rounding it. Vergo rejects this conversion on 32-bit processors.

A conversion to an integer drops the fraction. When the integer type cannot hold the rest, as in `uint8(300.0)` or `int(math.NaN())`, Go still returns some number, and which one depends on the processor. **The model panics there instead**, and the report says so. A rule is then proved only if such a conversion never happens, or if the rule does not depend on it. `vergo try` runs the compiled function, so it can find an input where the number is wrong, as for `int64(price*100 + 0.5)` with a price of 1e17.

## Rules

One theorem carries most proofs: rounding keeps the order of exact results. Vergo derives from it that

* adding a number that is not negative never makes a sum smaller,
* a difference is positive exactly when the first number is larger,
* a product with a factor from 0 to 1 is not larger than the other factor, and a quotient behaves in the opposite way,
* larger operands give larger results, which also bounds a result when the operands have constant bounds,
* conversions keep order and signs, and an integer never becomes NaN,
* an integer of up to 53 bits survives the way to `float64` and back, and one of up to 24 bits the way to `float32`,
* a result is NaN only in the cases that IEEE 754 lists.

This is enough to prove that `float64(part) / float64(whole) * 100` is between 0 and 100, also as an integer, when `0 <= part && part <= whole && whole > 0`, and for rules such as

```go
func RuleSalePriceNotNegative(price, rate float64) bool {
	return !(price >= 0 && price < 1e9 && rate >= 0 && rate <= 1) || SalePrice(price, rate) >= 0
}
```

Without `price < 1e9` this rule is false. An infinite price gives `Inf - Inf`, which is NaN, and `vergo try` finds that input.

The facts are ordinary Lean theorems, so a mistake in them cannot make a false rule pass. Lean compiles them once for a run of `vergo verify`, which takes up to a minute when a rule needs them.

## Model boundary

| Probe | Use |
|---|---|
| SumBits, Negative, Shared | The bits of a result, also through a call |
| Int64to32, Uint64to32 | 64-bit integers to `float32` on 32-bit processors |

`min`, `max`, `math.Sqrt` and `math.FMA` on floating-point numbers are also outside. A rule stays `unproved` when it needs a fact about a floating-point sum in a loop, or how large a rounding error is.

In the [rules benchmark](../../rule-coverage.md), a rule about a discount moves from blocked to proved. New rules about a sale price and a whole percentage are proved too, and one that forgets rounding is shown to be false. The [32-module benchmark](../../module-coverage.md) rises from 730 to 743 accepted functions of 5,476, such as `durationFromTokens` in `golang.org/x/time/rate` and `incrementCurrentInterval` in `cenkalti/backoff`.

## Checks

The oracle compares about 6,000 compiled Go results per architecture with fresh and JSON-restored evaluation and with Lean. For each of the eight operations it takes every pair of 22 special values, such as both zeros, subnormal numbers, 1 and its neighbors, the largest numbers, infinities and NaNs, and 200 random pairs, half of them close enough to cancel. The Lean definitions also agreed with compiled Go on 200,000 random pairs for each operation, in a run that is not part of the tests. About 1,600 conversions include integers halfway between two floating-point numbers, and `float64` numbers around the largest and smallest `float32`. About 1,100 conversions to integers include the numbers next to both limits of each type.

Ten changes to the definitions of the operations are rejected, such as rounding ties up or giving a product the wrong sign, and so is a different operation in one of the two forms. Restored IR that reads the bits of a sum, mixes widths adds integers as floating-point numbers or converts without a check of the range is rejected too. The products and sums are loaded for six processor settings. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestFloat'
go test -count=1 ./cmd/vergo -run 'TestConformance/m72'
```
