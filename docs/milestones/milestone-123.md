# Milestone 123 — More rules from real projects

[Rules about lockers](../../testdata/rules/shop/lockers_test.go) · [Rules about posters](../../testdata/rules/shop/posters_test.go) · [Rules about the catalog search](../../testdata/rules/shop/lookups_test.go) · [Step tests](../../cmd/vergo/prove_steps_test.go) · [Step library](../../cmd/vergo/rule_steps.lean) · [Product tests](../../cmd/vergo/prove_products_test.go) · [Product library](../../cmd/vergo/rule_product.lean) · [Tests of loops that collect](../../cmd/vergo/prove_collected_test.go) · [Hash tests](../../cmd/vergo/prove_hash_test.go)

```go
func RuleLockerOneMember(perMember, open, total int, id, member, other, hall string) bool {
	l := NewLockers(LockerLimits{perMember, open, total})
	if l.Assign(id, member, hall) != nil || l.Assign(id, member, hall) != nil {
		return false
	}
	return other == member || l.Assign(id, other, hall) == ErrLockerTaken
}
```

Vergo accepted this code before, but found no proof: `Assign` changes three maps, and the rule calls it three times. This milestone proves such rules and four other kinds that came up in real projects. It accepts no new Go code and adds no assumption.

## Many calls, one after another

The proofs so far first put the code of every function into the rule, and then looked at all cases at once. That repeats a struct at every place that reads one of its fields, so the rule grows with each call.

A new library runs the code of the rule call by call, as Go does. It keeps each struct in its simplest form, drops the branches that cannot happen, and joins two branches that go on in the same way. This helps with

* **registries** that keep several maps in step, when a rule calls their methods several times
* **options**, as in `NewPoster(width, height, WithPrice(cents, currency), WithTitle(title))`, when a rule reads many fields back
* **short loops** with a constant limit, such as one that reads a number in groups of seven bits

Lean also checks for each rule that two versions of its model agree. For a rule that reads the result of the same constructor many times, this check took too many steps. It now goes one step at a time there.

## Hashes that mix sums and shifts

```go
func ShelfSlot(article int32) int32 {
	k := uint32(article)
	k += ^(k << 9)
	k ^= k >> 14
	…
}
```

Vergo undoes such steps from the last one to the first. It now also undoes `k += k << 9`, `k = ^k + k<<15`, `k = k<<15 - k - 1` and an exclusive or with a constant between shifts. It handles hashes of signed numbers, and rules that say that two hashes are equal exactly if the inputs are.

## Products that may not fit

```go
func Area(w, h uint64) (uint64, error) {
	a := w * h
	if h != 0 && a/h != w {
		return 0, errTooLarge
	}
	return a, nil
}
```

Vergo now knows that this test finds exactly the products that do not fit. It also proves once, from the code of Go, that `bits.Mul64` returns the two halves of the whole product.

## Loops that collect and loops that shorten

* **Parts of a text.** A rule can say that no part that a loop cuts out of a text is empty. It can also say that no part is in a set of words that the loop leaves out. This also works if the code adds one more part after the loop.
* **Text that is cut to a size.** A rule can say that a text is valid UTF-8 and short enough after a loop took characters away, also if the code then adds `"…"`, and if one of two loops does it, depending on the limit.

## What stays unproved

We also tried five rules about public Go modules that no earlier work was tuned for. Vergo proves one of them, about a product that may not fit. The others show what is missing:

* **A loop that calls a function which only works for some arguments.** An example is `off, end = NextLabel(s, off)`, which panics for a negative `off`. Vergo first shows that such a call ends for every argument, and does not use what the loop knows about `off`.
* **A loop with many variables and many branches that build text**, such as one that writes escapes for special bytes, or follows pointers in a packet. The search ends at its limit.
* **Two calls of `url.Parse` with different texts.** Vergo does not know that they fail for the same reasons.

Smaller gaps:

* a tokenizer that changes each part with `strings.ToLower`, works on `[]rune`, or adds parts through a function literal
* a hash with many steps on 64-bit numbers
