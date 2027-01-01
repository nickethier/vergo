# Milestone 82 — Parse numbers with strconv, and return errors of your own types
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m82_parsing/probes.go) · [Rejected functions](../../../testdata/conformance/m82_parsing/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m82_parsing/verify/) · [Conformance suite](../../../testdata/conformance/m82_parsing/suite.yaml) · [Errors](../../../internal/core/error_values.go) · [Copies of strings](../../../internal/core/string_copy.go) · [Differential test](../../../internal/core/error_values_test.go)

`strconv.Atoi`, `ParseInt`, `ParseUint` and `ParseBool` now work. **Vergo translates them from their Go source.** A function can also return a value of its own type as an error, as in `return 0, &RangeError{Value: n}`.

## What the proofs establish

* **Port** calls `strconv.ParseUint(s, 10, 16)`. It accepts exactly the nonempty texts of decimal digits up to 65535, returns the number, and returns an error for every other text. It never panics. This is a proof about the loop in Go's own parser.
* **Admit** tells two errors of a helper apart. The proof states the result and the error for every input.

They cover linux/386 and linux/amd64.

## How it works

**Errors of your own types.** The model of an error is still only whether it is nil. A value that becomes an error gives a non-nil one, even if it is a nil pointer, as in Go. The model says nothing about the fields. The expressions that compute them stay in the model, with their panics.

**Errors that are numbers.** The parsers return constants of a type `type Error int`, and compare them with each other. When every error of a function is nil or a nonzero constant of one such type, its callers in the model get the number, and 0 for nil. So `err == ErrRange` has an exact model. The same works for a type of your own. The function that you verify still returns whether the error is nil.

**Constant arguments.** Nearly every call gives the base and the size as constants. The parser then gets a separate model for them, without the code for other bases.

**Copies of strings.** The errors of strconv hold a copy of the text, made by `strings.Clone`. Vergo recognizes its three steps: make a slice of the same length, copy the text, and use the slice as a string. The check that the slice has a first byte stays in the model.

## Errors in fmt.Errorf

`fmt.Errorf("room: %w", err)` calls the `Error` method of `err`. Vergo now follows an error to the types that it can have, and accepts it if it can show that their methods always return and change nothing.

It cannot show that for the errors of strconv, because their method quotes the text in a loop. Vergo's owner approved an assumption for these errors only: `Error` of `strconv.NumError` always returns and changes nothing. Reports name it for each function that puts such an error into a message. It covers only errors that strconv itself makes. A program can also make a `strconv.NumError` around an error of its own, whose method could do anything, and that is still rejected.

## Remaining rejections

| Probe | Use |
|---|---|
| Disguised | A `strconv.NumError` that the program made, in `fmt.Errorf` |
| Counts, Spins, Passed | An error in `fmt.Errorf` whose method changes a variable or never returns |
| Based | A base that is an input, whose model is too large for Lean |
| Same | Two errors compared that are not constants of one type |
| Computed | A comparison with an error that could be the number 0 |
| Kept | A field that is read after the struct became an error |
| Text, Asserted, Is | The `Error` method, a type assertion and `errors.Is` |

`strconv.Itoa`, `FormatInt` and `Quote` fill an array or a slice of bytes, which has no model there yet. They still work inside an error message.

`vergo verify` has no automatic proof yet for a [Go rule](../../rules.md) that uses a parser, because Lean runs out of time on its loops. Such a rule is `unproved`, and `vergo try` tests it. A rule about a function that returns its own error type can be proved.

## Effect on the benchmarks

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 746 to 770 of 5,476, for example `ParseDuration` in the Prometheus common library and the comparison of pre-release versions in Masterminds/semver. None are lost. Lean confirmed that the generated model agrees with the extracted code for all 24, on both platforms. The [rules benchmark](../../rule-coverage.md) has two new rules: one about an error type of its own, which is proved, and one about a parser, which is modeled and not proved yet.

## Checks

The oracle compares 547 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include the largest and smallest numbers of each size and the numbers next to them. Each function also runs with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.
