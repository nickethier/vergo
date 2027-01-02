# Write rules

Use a package-level function named `Rule` followed by a nonempty suffix whose first character is not a lowercase letter. A rule takes at least one input, returns a single `bool` and lives in a `_test.go` file. It has no type parameters and is not variadic. `go test` ignores it. It returns `true` for inputs that it is not about.

`vergo scan` names functions that are worth a rule and writes a first one for each. Those are guesses from the types and names. Change them to say what the code should do, then run `vergo try`. If scan says that Vergo cannot model a function, a rule about it is still worth writing, because `vergo try` tests it against the real code.

[`examples/rules/refund`](https://github.com/nickethier/vergo/blob/main/examples/rules/refund/README.md) is a complete rule. Copy its shape: a comment that says what must be true, a `RuleXxx` function, and `vergo try` then `vergo verify ./...`.

For binary parsers, start with the function that creates the reader from input bytes. Check its position after calls through helpers, including on a short read. When a parser uses `io.ByteReader`, test a reader that implements it and a wrapper that exposes only `Read`.

For a value receiver that clones a map field, check both the caller’s original entries and the result. Vergo can follow `s.M = maps.Clone(s.M)` immediately followed by `for k, v := range s.M { s.M[k] = v + 1 }`. Try nil and empty maps separately. A struct copy alone shares the map, and even a clone shares referenced values.

For `strconv.ParseFloat(s, 64)`, write a rule about how the caller handles the value and checks `err == nil`. The reported `parse_float64` assumption allows any float64 on success and positive zero or either infinity on failure. Check for NaN, infinity and negative zero when they matter. Test syntax, rounding and detailed errors in Go. The model gives each call an independent answer, even for identical text.

For a `[]float64` sorted by `slices.Sort`, guard `0 <= i && i <= j && j < len(ys)` before reading the result. Then use `math.IsNaN(ys[i]) || ys[i] <= ys[j]`. Go puts NaNs first, so checking only the later value misses a possible NaN at the earlier index. For a percentile, handle the empty slice before computing `last := len(ys) - 1`. The index `last - last/20` avoids multiplication overflow and is zero for a singleton.

## Shapes that work well

For this code:

```go
func CanRefund(paid, refunded, amount uint64) bool {
	return refunded <= paid && amount <= paid-refunded
}

func Clamp(x, lo, hi int) int { return max(lo, min(x, hi)) }

func Highest(bids []int) int {
	best := 0
	for _, b := range bids {
		best = max(best, b)
	}
	return best
}

func ParseAddress(s string) (user, host string, ok bool) {
	parts := strings.Split(s, "@")
	if len(parts) != 2 || parts[0] == "" || parts[1] == "" {
		return "", "", false
	}
	return parts[0], parts[1], true
}
```

these rules are proved:

```go
// A limit: a refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}

// Repeating changes nothing.
func RuleClampTwice(x, lo, hi int) bool {
	y := Clamp(x, lo, hi)
	return Clamp(y, lo, hi) == y
}

// Every element: take an index as an input.
func RuleHighest(bids []int, i int) bool {
	return i < 0 || i >= len(bids) || Highest(bids) >= bids[i]
}

// There and back: the parts give the input again.
func RuleParseAddress(s string) bool {
	user, host, ok := ParseAddress(s)
	return !ok || user+"@"+host == s
}
```

Say both directions where both matter. `RuleCanRefund` still holds if `CanRefund` always returns `false`. A second rule can say which refunds must be allowed.

## Mistakes to avoid

- **Overflow in the rule.** Go arithmetic wraps around in a rule too. If the code tests `used+n > limit`, a rule that computes `used+n` makes the same mistake. Write `n <= limit-used`, after a check that `used <= limit`. If that repeats the code, use a larger type instead, as in `uint64(used)+uint64(n) <= uint64(limit)` for `uint32` numbers. Vergo then still warns that the sum can wrap around. Say why it cannot.
- **A copy of the code.** A rule that repeats the function's body proves only that the code equals itself.
- **Too many inputs left out.** Each `return true` at the start removes inputs. `vergo try` says how many inputs ended there. If that is nearly all of them, build valid inputs in the rule from simpler ones.
- **Forgotten inputs.** The rule must hold for nil pointers, empty slices, the smallest `int`, NaN and text that is not UTF-8. If the code need not handle one, the person decides that.

## When a rule stays unproved

Try these in order, and stop when one works:

1. **More time.** Only if the reason says that the time ran out, use `-timeout 5m`. If it says that more time would not help, a longer `-timeout` changes nothing, so go to the next step.
2. **Another form of the same rule.** Take an index as an input instead of looping in the rule. Split a rule that says two things into two rules. This must not make it say less. For a rule that the person has accepted, ask before you rewrite it.
3. **A refactor that keeps the behavior.** Move a decision out of a loop or away from I/O into a small function, and write the rule about that function.
4. **A proof in Lean.** See [Contracts and proofs in Lean](lean.md). It takes much longer, so ask first whether the rule is worth it.

A limit on the inputs, such as `len(s) > 1000`, can also make a proof possible. It makes the rule say less, so the person decides.

If nothing works, keep the rule. `vergo try` still tests it.

What Vergo can prove changes with each release: [Go rules](https://github.com/nickethier/vergo/blob/main/docs/rules.md)
