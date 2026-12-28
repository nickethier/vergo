# Milestone 118 — Rules about text

[Rules about shelf labels](../../testdata/rules/shop/shelves_test.go) · [Rules about UTF-8](../../cmd/vergo/prove_valid_test.go) · [Rules about Atoi](../../cmd/vergo/prove_atoi_test.go) · [Rules about joined parts](../../cmd/vergo/prove_rejoin_test.go) · [UTF-8 library](../../cmd/vergo/rule_valid.lean) · [Atoi library](../../cmd/vergo/rule_atoi.lean) · [Join library](../../cmd/vergo/rule_join.lean)

```go
func RangeOf(code string) string {
	parts := strings.Split(code, "-")
	for i, part := range parts {
		if trimNumber(part) != part {
			return strings.Join(parts[:i], "-")
		}
	}
	return code
}

func RuleRangeStartsCode(code string) bool {
	return strings.HasPrefix(code, RangeOf(code))
}
```

Vergo accepted this code before, but found no proof. The same was true of rules about cut titles, settings with numbers, and labels that are written and read back. This milestone proves them. It accepts no new Go code and adds no assumption.

## What Vergo knows now

A Lean library proves once what a function of the standard library returns. For each rule, Lean then checks that the model of the rule has the same function.

* **UTF-8.** `utf8.ValidString` is true for a text that is a list of encoded characters. A valid text stays valid if it is cut before a byte that starts a character. `strings.ToValidUTF8` returns a valid text if its replacement is valid. `utf8.DecodeLastRuneInString` returns the size of the last character.
* **Numbers in text.** `strconv.Atoi(s)` and `strconv.ParseInt(s, 10, 64)` return the number that the digits stand for. The empty text gives an error. `strconv.Atoi(strconv.Itoa(n))` is `n`.
* **Parts that are joined again.** If a text is split and its first parts are joined with the same separator, the result starts the text and is not longer. This also holds with the separator and the start of the next part after it.
* **Searches in a joined text.** A search for a byte in `a + b` looks in `a`, then in `b`. If `shelf` has no slash, the first slash of `shelf + "/" + item` is right after `shelf`.

## The search for proofs

* **Trim functions.** A function that returns a text and joins none often returns a part of its input. Vergo tries to prove that the result is not longer, and uses it for loops that call the function.
* **Long inputs.** Vergo shows that a call ends for every input, so that one proof covers all calls. That fails for a loop such as `part = part[:len(part)-1]`, because `len(part)-1` can wrap around in the model for a list that no `int` can count. It then proves the same for all inputs with a length that an `int` can hold, and shows for each call that its input is one of them.
* **Lists that do not change.** A loop over `strings.Split(s, "-")` keeps the list in a variable. The proof now uses that it is the list of the parts of `s` in every pass.
* **Short strings.** If a proof ran out of steps, Vergo stopped. It now makes its second attempt, which assumes that strings are shorter than 2<sup>56</sup> bytes, in this case too. It already did so when the first attempt ended without a proof.

## What stays unproved

* `utf8.Valid` for a `[]byte`, except that it ends without a panic
* `strconv.ParseInt` with another base or size, and `strconv.ParseUint`, beyond the range of the result
* the parts of a text after the first ones, joined again, as in `strings.Join(parts[1:], "-")`
* a search for a longer text, as with `strings.Index`, in a joined text
