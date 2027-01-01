# Milestone 121 — Prove how Go writes numbers into texts
Historical, not current behavior.

[The proof](../../../stdlib/README.md#numbers-in-fmt) · [Go's code after the edits](../../../stdlib/fmt/number/number.go) · [The edits](../../../stdlib/fmt/number/number_test.go) · [Vergo's definition](../../../internal/contracts/Padded.lean)

Code such as `fmt.Sprintf("%04d-%02d", year, month)` is common, but Vergo cannot translate `fmt`, which finds out the types of its arguments while it runs. It [trusts a short definition](milestone-117.md#numbers-with-a-width) of the result instead. This milestone supports the part of that definition about whole numbers with a proof.

## What is proved

After `fmt` has read the format and the type of the argument, it calls `fmtInteger`. That function writes the digits from the back, then zeros if the format asks for them, then the sign, and a second function adds spaces. The proof says:

- The code always returns, without a panic.
- The text is exactly what Vergo's definition says, for `%d`, `%4d`, `%04d` and `%-4d`.
- This holds for every number of 64 bits, signed or not, and for every width up to a million, which is the largest that `fmt` accepts. It holds on 64-bit and 32-bit processors, for Go 1.26 and Go 1.27.

The proof uses the same definition that rules use. If that definition had a mistake, such as zeros in front of the minus sign, the proof would fail.

## What it is about

The proof is about Go's code with a few small edits, as in [milestone 120](milestone-120.md#proofs-about-edited-code). A test makes the edited code again from the installed Go release, and compares its results with `fmt.Sprintf`. Reports that name this assumption now also mention the proof, and what it covers.

## What is still assumed

- The reasons for the edits.
- `fmt` reads the format correctly, finds the type of the argument, and passes on the number and the width.
- `%s` and `%v` put a string into the result as it is.
