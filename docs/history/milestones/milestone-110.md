# Milestone 110 — Faster and stronger proofs
Historical, not current behavior.

[Rules about shares](../../../testdata/rules/shop/sharing_test.go) · [Rules about parsed numbers](../../../testdata/rules/shop/deliveries_test.go) · [Prover for loops](../../../cmd/vergo/rule_loop.lean) · [Proof library](../../../cmd/vergo/library.go) · [Search for failing inputs](../../../internal/try/try.go)

This milestone accepts no new Go code and adds no assumption. It proves more rules about code that Vergo already accepted, makes some proofs much quicker, and finds failing inputs that `vergo verify` used to miss.

## Failing inputs that were missed

`vergo verify` first looks for an input that breaks a rule. All rules of a package run in one process. If one rule ended that process, the rules after it were never tried, and the output did not say so. For example, a rule that calls `make([]int, n)` runs out of memory for a large `n`.

This hid a mistake in code such as this:

```go
func Page[T any](xs []T, page, size int) []T {
	if page < 1 || size < 1 {
		return nil
	}
	start := (page - 1) * size // wraps around for a very large page
	if start >= len(xs) {
		return nil
	}
	return xs[start:min(start+size, len(xs))] // and then start is negative
}
```

A rule that a page has at most `size` elements is false, because the function panics. Vergo reported the rule as `unproved` if a rule before it had run out of memory.

The rules after such a rule now run in a new process. The rule itself is tried again with numbers from -4096 to 4096, and the result says so. Every other way to end the process, such as `os.Exit`, is reported as before.

## More proofs

* **Several stores in one pass.** A loop can store in an element, read it back and store again, as in `out[i] = total / n; if i < total%n { out[i]++ }`. This proves that a bill is split fairly: earlier shares are at least as large as later ones, and by one at most.
* **Loops with a constant number of passes.** Vergo follows a loop of up to 64 passes one pass at a time, also if it is nested or left with `continue outer`. Rules about the exact result are then proved in a few seconds.
* **Parsed numbers.** A rule about `strings.Cut`, then `strconv.Atoi` on a part, then a check of the range had no answer after five minutes. It is now proved in about half a minute. The proof that a call ends now holds for every list within the length limit, so it also covers a part of a text, and it is used again for the next call of the same function.
* **Pages.** After a test such as `page > len(xs)/size`, the start `page*size` cannot wrap around. Vergo now uses that, so [rules about a page of results](../../../testdata/rules/shop/pages_test.go) are proved.
* **Impossible paths.** Whether a path can happen after a search in a text was checked by splitting into cases. A lemma now answers most of these at once. On one rule this step went from 30 seconds to one.

## The first run

Lean compiles Vergo's proof library once for each version of Vergo. That takes a minute or two.

* `vergo setup` now does this, so the first proof does not wait. `-library=false` leaves it out.
* If the library is still missing, `vergo verify` starts on it while it looks for failing inputs. It says what it is doing and how many parts are done.
* The time no longer counts towards the limit of a rule. Before, it could take away the second attempt of a rule about texts.
* The library and the rules share a fixed number of Lean processes. A rule that waits for the library makes room for others.

## What stays unproved

* loops that go down, or that store at another place than the one they are at
* a page that ends at `min(start+size, len(xs))`. In the model a slice can be almost as long as an `int` can count, and then `start+size` wraps around
* loops of more than 64 passes, or with more than 12 cases, whose exact result matters
* some rules whose last step is a long calculation with multiples of 2<sup>64</sup>. Lean's `omega` can then run until the time limit
* a false rule about parsed numbers for which no failing input is found. Giving up on it can take two minutes

## Checks

Rules that are false for one rare value are in the tests beside the true ones, so that only the proof decides. None of them is proved.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/try ./internal/check
go test -count=1 ./cmd/vergo -run 'TestStoreTwiceRules|TestConstantLoopRules|TestPortRules|TestPageRules|TestLibrary|TestSetup'
```
