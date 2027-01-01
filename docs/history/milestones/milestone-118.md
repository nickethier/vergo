# Milestone 118 — Rules about text and bits
Historical, not current behavior.

[Rules about shelf labels](../../../testdata/rules/shop/shelves_test.go) · [Rules about UTF-8](../../../cmd/vergo/prove_valid_test.go) · [Rules about Atoi](../../../cmd/vergo/prove_atoi_test.go) · [Rules about joined parts](../../../cmd/vergo/prove_rejoin_test.go) · [UTF-8 library](../../../cmd/vergo/rule_valid.lean) · [Atoi library](../../../cmd/vergo/rule_atoi.lean) · [Join library](../../../cmd/vergo/rule_join.lean) · [Rules about trays](../../../testdata/rules/shop/trays_test.go) · [Rules about words](../../../cmd/vergo/prove_words_test.go) · [Word library](../../../cmd/vergo/rule_words.lean)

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

## Bits and words

```go
func (t *Trays) Fill(pos uint64, width uint8, count uint64) {
	mask := uint64(1)<<width - 1
	t.words[pos>>6] = t.words[pos>>6]&^(mask<<(pos&63)) | (count&mask)<<(pos&63)
}
```

Vergo proves that such a counter reads back what was stored. It proved rules about shifts and masks before, but only with a width that is a constant or with one shift at a time.

* **Masks of any width.** `1<<width - 1` has `width` ones at the end. So `x & (1<<width - 1)` is the rest of a division, and the bits of `x &^ (m<<off) | (v&m)<<off` are those of `v` inside the field and those of `x` outside of it. A proof uses the numbers or goes through the bits.
* **`math/bits`.** `Len`, `TrailingZeros` and `OnesCount` for 32 and 64 bits are proved once from the code of Go. A rule then uses that `Len64(x)` is the place of the highest one, and not the table that Go looks it up in. This also works in a loop over a list of words.
* **Bit sets.** An index such as `i>>6` is less than `len(words)` if `i` is less than `64*len(words)`.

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
* a rule about a bit set with an unknown number of words, if the code adds the size of a word to an index. In the model a slice can be almost as long as an `int` can count, and then `64*len(words)` wraps around
* the exact number of ones that a loop with `OnesCount64` adds up
