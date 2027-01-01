# Milestone 98 — Text built in pieces
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m98_pieces/probes.go) · [Rejected functions](../../../testdata/conformance/m98_pieces/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m98_pieces/verify/) · [Conformance suite](../../../testdata/conformance/m98_pieces/suite.yaml) · [Lowering](../../../internal/core/text_builders.go) · [Differential test](../../../internal/core/pieces_test.go) · [Example rules](../../../testdata/rules/shop/labels_test.go)

Much Go code puts a text together with a `strings.Builder`:

```go
func PackingList(items []string) string {
	var b strings.Builder
	for _, item := range items {
		b.WriteString("- ")
		b.WriteString(item)
		b.WriteByte('\n')
	}
	return b.String()
}
```

Vergo now has a model of such functions. The standard library builds its results in the same way, so these work too: `strings.ToLower`, `ToUpper`, `Join`, `Repeat`, `Map` and `Fields`, and `Replace` and `ReplaceAll` with a constant old text. So do the conversions between a string and its characters: `[]rune(s)`, `string(r)` and `string(runes)`.

## The model

A builder holds the bytes written so far. A local builder that code uses only through its methods is therefore a slice of bytes:

| Go code | What Vergo models |
|---|---|
| `var b strings.Builder` | `var b []byte` |
| `b.WriteString(s)` | `b = append(b, s...)` |
| `b.WriteByte(c)` | `b = append(b, c)` |
| `b.WriteRune(r)` | `b = utf8.AppendRune(b, r)` |
| `fmt.Fprintf(&b, "%d", n)` | `b = append(b, fmt.Sprintf("%d", n)...)` |
| `b.String()` | `string(b)` |

Vergo makes a copy of the function with these changes and translates the copy. A function that gets a pointer to the builder gives the bytes back as a result, and its caller stores them.

## Why this is sound

* **The methods.** The right side is what the methods do in the source of the standard library. Vergo compares that source with the text that it knows, and does not use the model if one method differs. `Fprintf` gets the same check: it writes the bytes that `Sprintf` returns.
* **Copies.** `strings.Builder` panics if a copy of it is written to. Vergo follows a builder only if nothing copies it, keeps its address in another variable or uses it in a function literal.
* **Grow.** `b.Grow(n)` panics for a negative number, and so does the model. `strings.Map` asks whether the capacity is 0, which is true until something was written or `Grow` got a positive number.
* **Characters.** `[]rune(s)` runs in the Go runtime. Its model is a small Go function that does what the language specification says: one element for each step of `range`, and the replacement character for a number that is no character.

There is no new assumption. `Fprintf` needs the one about [`Sprintf`](milestone-92.md).

The differential test runs 22 functions as compiled Go, in the evaluator and in Lean, for linux/386 and linux/amd64. It includes invalid UTF-8, letters whose lower case has another length, and numbers that are no characters.

## What the proofs establish

* **Build** returns each text followed by a semicolon, in order. Nothing panics.
* **Tag** puts a name and a number between two characters of two bytes each.
* **Pair** quotes two texts with a function that gets the builder.
* **Character** returns one byte for an ASCII character, and the replacement character for a number that is no character.

The contracts cover linux/386 and linux/amd64.

## Rules

`vergo verify` proves rules such as these by itself:

```go
func RulePackingListStarts(items []string) bool {
	return len(items) == 0 || strings.HasPrefix(PackingList(items), "- "+items[0])
}

func RulePageAddressHasNoSpace(name string) bool {
	return !strings.Contains(PageAddress(name), " ")
}

func RuleEngravingAtMostBytes(text string) bool { return len([]rune(text)) <= len(text) }
```

It proves how a text starts and ends, its length, and which bytes it can have. It knows what `Join`, `ToLower`, `ToUpper` and `ReplaceAll` return. Go panics if an `int` cannot hold the length of a text. If a rule has no proof for every length, Vergo assumes that strings are shorter than 2<sup>56</sup> bytes, and `vergo verify` says so. [The guide](../../rules.md#rules-that-join-replace-or-change-case) says which rules still need a limit on the length.

It also knows what `Repeat` returns, and that `Fields` returns at most `len(s)` parts, none of them empty or with a space in it. Rules about these functions stay `unproved` for 32-bit targets.

## Remaining rejections

| Probe | Use |
|---|---|
| Copied, Two | A copy of a builder, or a second name for it |
| Later | A function literal that writes to a builder |
| page.Add | A builder in a struct |
| Used | The number of bytes that `WriteString` returns |
| quote, counted, Result | A function with a builder as its parameter when it is verified alone, or when it also has results |
| both, Same | One builder for two parameters |
| Writer | A builder as an `io.Writer`, except in `fmt.Fprintf` |
| Title | `strings.Title` |
| Named | A conversion to or from a type such as `type name string` |

A `strings.ReplaceAll` whose old text is not constant is rejected as before.
