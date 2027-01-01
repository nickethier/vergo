# Milestone 131 — Slices that fit in a computer
Historical, not current behavior.

[Proof attempts](../../../cmd/vergo/prove.go) · [Limits](../../../cmd/vergo/prove_loop.go) · [Tests](../../../cmd/vergo/prove_short_slices_test.go) · [Guide](../../rules.md#watch-for-overflow-inside-a-rule)

This rule looks true, but Vergo could not prove it:

```go
func (r *CupRack) Put(c Cup) { r.Cups = append(r.Cups, c) }

func RuleCupRackOneMore(r CupRack, c Cup) bool {
	n := len(r.Cups)
	r.Put(c)
	return len(r.Cups) == n+1
}
```

In the model a slice can be as long as an `int` can count. For the longest one, `n+1` wraps around. In a list of flags with 64 in each word, the same happens to the number of a flag, `w<<6`, for much shorter slices, which still fit in no computer.

## The assumption

A proof can now assume that slices have fewer than 2<sup>56</sup> elements. It is a named assumption: `vergo verify` prints it if a rule in the run needs it, and `--json` lists it with the rule. It has the same limit as the one for the [length of strings](../../rules.md#rules-that-join-replace-or-change-case).

* **Only if there is no other proof.** Vergo first looks for a proof for slices of every length. It makes the attempt with the limit if that fails, and if the code or the rule makes a list, multiplies, shifts, or adds to a length. If it already had to limit the length of strings, it keeps that limit.
* **Only where it is certain.** Each element has to take at least one byte. Go can make a `[]struct{}` of any length, so a rule about one gets no limit. It also applies only to 64-bit targets.
* **All slices of the input.** That includes slices of structs, slices in the fields of a struct, and slices of slices. It does not include maps.

For a rule that turns the index of a word into the number of a flag, the first attempt gets fewer steps, so that both fit in the time limit of two minutes. It keeps all of them if the rule compares a length with a large constant, because it then hardly ever needs the assumption.

Vergo also looks through the result of a call that can panic in rules without loops. It did not see before that `len(words) * 64` is at least `len(words)` if a function returned the product.

## What stays unproved

* The number of flags that a loop adds up with `OnesCount64`, compared with a search for the first one
* The size of a page such as `xs[start:min(start+size, len(xs))]`, which needs more steps of arithmetic than the search tries
* `len(xs) + n` for any `n`, unless the rule limits `n`

## Reproduce

With Lean 4.22.0 on PATH, run

```sh
go test ./cmd/vergo -run 'TestShortSliceRules|TestFlagRules|TestShortenSlices|TestAddsToLength'
```
