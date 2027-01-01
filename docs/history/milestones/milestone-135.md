# Milestone 135 — Reading keys back and changing one part
Historical, not current behavior.

[Rules about keys](../../../testdata/rules/shop/keys_test.go) · [Keys](../../../testdata/rules/shop/keys.go) · [Rule tests](../../../cmd/vergo/prove_keys_test.go) · [Rules about ledgers](../../../testdata/rules/shop/ledger_test.go) · [More rule tests](../../../cmd/vergo/prove_updates_test.go) · [Step library](../../../cmd/vergo/rule_steps.lean)

```go
func ParseRecordKey(key string) (kind, id string, err error) {
	kind, id, ok := strings.Cut(key, "/")
	if !ok || kind == "" || id == "" {
		return "", "", errBadKey
	}
	return kind, id, nil
}

func RuleRecordKeyReadsBack(kind, id string) bool {
	k, i, err := ParseRecordKey(RecordKey(kind, id))
	return !namesKind(kind) || id == "" || err == nil && k == kind && i == id
}
```

Many programs join parts to a key and cut the key later. The usual rule about them says that the cut returns the same parts. Vergo could find a key that breaks such a rule, but it could rarely prove one. This milestone adds the missing proof steps. It also proves rules about code that changes one element or one part, which [milestone 124](milestone-124.md) made possible to check. It accepts no new Go code and adds no assumption.

## Keys

The library that runs a rule [step by step](milestone-123.md) now knows where a byte is in a text that was joined from parts:

* If the first part does not have the byte, the search goes on in the next part. `strings.Contains(kind, "/")` in the rule decides that.
* If nothing is known about an input, such as `key`, the proof takes two cases: the text does not have the byte, or it is `a + "/" + b` and `a` does not have it.
* A cut at the length of the first parts returns these parts.
* A letter from a table is not a byte that the table lacks, so a [code written letter by letter](milestone-134.md) is one part of a key like any other.

This works for `strings.Cut`, `strings.CutPrefix` and `strings.IndexByte`, for keys with several parts, and for parts that are fields of a struct.

## Counters in an array

```go
func (v *Visits) Add(day uint) {
	v.days[day%7]++
	v.all++
}
```

An index such as `day%7` is always inside of the array. After a write to an element that the input chooses, reading an element has two cases: it is the same one, or it has its old value. So rules can say what one or more calls of `Add` do.

## Numbers added to a text

`strconv.AppendInt` and `strconv.AppendUint` with base 10 write their digits in a loop, in a different way in Go 1.26 and 1.27. Lean now proves for both that the result is the old text with the number behind it, the same digits that `strconv.Itoa` returns. A rule such as `strings.HasPrefix(TotalLine(cents), "total ")` follows from that.

## One new part

If a function splits a text, replaces the first part and joins the parts again, the result starts with the new part. An example is a function that hides the first part of a card number. Like other rules that split texts, this uses the existing assumption that strings are shorter than 2<sup>56</sup> bytes.

## Limits

* Rules that read a key with `strings.SplitN` or `strings.LastIndexByte` often stay `unproved`, because these functions search in a loop.
* A rule that decodes the letters of an id and expects the same bytes again stays `unproved`.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./cmd/vergo -run 'TestKeyRules|TestUpdateRules'
```
