# Milestone 134 — Functions with many steps in a row
Historical, not current behavior.

[Rules about vouchers](../../../testdata/rules/shop/vouchers_test.go) · [Vouchers](../../../testdata/rules/shop/vouchers.go) · [Rule tests](../../../cmd/vergo/prove_blocks_test.go) · [Step library](../../../cmd/vergo/rule_steps.lean) · [Rendering](../../../internal/core/panic_render.go) · [Rendering test](../../../internal/core/long_block_test.go) · [Comparison with Go](../../../internal/hunt/testdata/blocks/a.go)

```go
func (v Voucher) WriteCode(to []byte) error {
	if len(to) != 16 {
		return errVoucherSpace
	}
	to[0] = voucherLetters[v[0]>>3]
	to[1] = voucherLetters[(v[0]&7)<<2|v[1]>>6]
	…
}

func RuleVoucherCodePlain(v Voucher) bool { return !strings.Contains(v.Code(), "/") }
```

Encoders for ids often write one letter after another, without a loop. Vergo accepted such code, but Lean could not read the model: every index was a check of its own, and each check was nested in the one before. An id with 26 letters had more than 100 of them. This milestone makes the model smaller and proves rules about it. It accepts no new Go code and adds no assumption.

## Fewer checks

If a function does 48 or more checks in a row, its model now

* leaves out a constant index that is inside of an array, because Go refuses to compile any other
* has a check once if the code does it again for the same list and index, as `to[0] = a` and `to[0] = b` do
* joins up to eight checks into one condition. Each of them stops the function with a panic, so it makes no difference which one failed.

Everything else keeps its check. Both versions of the model leave out the same ones. Models of shorter functions do not change.

## Rules about the text

The library that runs a rule [step by step](milestone-123.md) learned that

* a mask or a shift keeps an index small, so that `letters[b&31]`, `letters[b>>3]` and `letters[(a&7)<<2|b>>6]` stay inside of a table with 32 letters
* a text has no letter that is missing in the table it was made from
* a joined text starts with its first part, as in `strings.HasPrefix(shop+"/"+code, shop+"/")`

For a long function, Vergo starts with these facts and leaves out the quick proof, which would only use up the time.

A rule about the length of a joined text, such as `len(v.Link(shop)) == len(shop)+17`, uses the existing assumption that strings are shorter than 2^56 bytes.

## Limits

* Each rule takes about half a minute for an id with 26 letters. Lean needs most of this to read the model.
* A rule that decodes the text and expects the same id again stays `unproved`.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestLongBlockChecks
go test -count=1 ./cmd/vergo -run TestLongBlockRules
go test -count=1 ./internal/hunt -run TestPackages/blocks
```
