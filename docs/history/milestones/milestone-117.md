# Milestone 117 — Outside calls that return lists and interfaces
Historical, not current behavior.

[Model](../../../internal/core/unknown_calls.go) · [Lean definitions](../../../internal/core/Answers.lean) · [Test functions](../../../internal/hunt/testdata/outside/outside.go) · [Comparison with Go](../../../internal/hunt/outside.go) · [True and false rules](../../../cmd/vergo/prove_outside_lists_test.go) · [Benchmark rules](../../../testdata/rules/shop/suppliers_test.go)

Since [milestone 105](milestone-105.md), rules can cover code that calls a store or a client, but only if each call returned a number, a text, an error or a struct. Many return a list, or another interface:

```go
type Item interface{ Raw() []byte }

func FirstRawLen(items []Item) int {
	for _, it := range items {
		if b := it.Raw(); len(b) > 0 {
			return len(b)
		}
	}
	return 0
}

type stored struct{ raw []byte }

func (s stored) Raw() []byte { return s.raw }

func RuleFirstRawLen(b []byte) bool { return FirstRawLen([]Item{stored{b}}) == len(b) }
```

Vergo rejected `FirstRawLen`, and now proves the rule. The [guide](../../modules.md#calls-to-code-that-vergo-does-not-know) says what works.

## Lists

The answer of a call is still an opaque value with a key of its own, so nothing links two calls. A list needs one more definition:

```lean
opaque rawList {α : Type} (limit : Nat) (good : α → Prop) (key : List (BitVec 8)) (part : Nat) :
    {xs : List α // (xs.length : Int) ≤ limit ∧ ∀ x ∈ xs, good x}
```

A proof can use two facts about it. The length fits an `int`, and each element is a value that Go can hold: an `int` in its range, or a text whose length fits an `int`. These are the facts that a rule already has about a list among its inputs. The empty list has both, so the definition says nothing false.

The prover adds the two facts wherever such a list occurs, also when a loop goes through it.

The code outside may keep the list that it returns. Vergo therefore treats it like the list of a caller: it can be read, cut and copied, but a write or an append is rejected.

## Interfaces

An interface from outside is a Boolean that says whether it is nil, as an input is. Its methods are more unknown calls. The assumption that inputs are not nil does not cover it, so `s.Partner().Offers(sku)` can panic, and a rule about it fails with a supplier that has no partner. `vergo try` now returns such nil values, also inside lists.

The code can put its own types beside unknown ones, as in `[]Item{stored{b}, other}`. A method call then splits into one path for nil, one for each type that the code puts there, and one for every other type. Vergo follows the known methods. Only the last path is an unknown call.

## Numbers with a width

`fmt.Sprintf("%04d-%02d-%02d", year, month, day)` has a model too. It covers `%04d`, `%4d` and `%-4d` with a width from 1 to 100. fmt itself has no model, so this extends what Vergo [trusts it to write](milestone-92.md). Reports state it as an assumption of its own, only where a rule uses a width. The tests compare it with real Go on 20,000 texts. Rules can use that the text has at least that many characters, and that different numbers have different texts.

## Why this is sound

- **No new assumption about outside calls.** They return and change nothing that the checked code uses, as before. A list adds only what its Go type says.
- **Compared with real Go.** The [tool that looks for wrong models](../../testing-and-ci.md) now writes the code behind an interface. Its methods return lists that share one array with room behind them, so a write or an append that Vergo missed would change a later answer. It accepted 381 random functions with outside calls and 27 written by hand, on amd64 and 386, and found no difference.
- **False rules fail.** The tests give Lean false rules without a search first: two calls with the same length, a list that is never empty, elements that are never nil, and what a known type says about an unknown one beside it.

## Model boundary

| Go code | Why |
|---|---|
| `s.Rows() [][]int`, `s.Errors() []error`, `s.Hash() [4]byte` | No answer for lists of lists or of errors, or for arrays |
| `s.Table() map[string]int`, `s.Any() any`, a function or a channel | No answer for these |
| `xs := s.All(); xs[0].N = 1`, `append(s.All(), x)` | The code outside may keep the list |
| `var c Counter = s` for an `s` of another interface type | The model does not know which type `s` has |
| A compiled `regexp.Regexp` in a package variable | Its methods are Go code that Vergo would have to translate |
| `%5s`, `%+d`, `%04x`, `%*d` | Only whole numbers in decimal have a width |
