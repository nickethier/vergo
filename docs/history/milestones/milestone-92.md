# Milestone 92 — Use the text that fmt.Sprintf returns
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m92_sprintf/probes.go) · [Rejected functions](../../../testdata/conformance/m92_sprintf/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m92_sprintf/verify/) · [Conformance suite](../../../testdata/conformance/m92_sprintf/suite.yaml) · [Lean definition](../../../internal/contracts/Decimal.lean) · [Differential test](../../../internal/core/sprintf_test.go) · [Rules](../../../cmd/vergo/prove_sprintf_test.go)

`fmt.Sprintf("%s:%s", tenant, name)` and `fmt.Sprintf("order-%d", id)` now work, for a constant format with `%s`, `%d` and `%v`, and strings and whole numbers as arguments.

## What Vergo trusts

fmt finds out the types of its arguments while it runs, which Vergo cannot translate. It assumes that the result is the format with each verb replaced by its argument: a string as it is, and a whole number in decimal digits, with a minus sign in front if it is negative. `%%` is a percent sign. The digits are defined in [Decimal.lean](../../../internal/contracts/Decimal.lean).

Vergo's owner approved this as a named assumption. Reports list it under a key that ends in `.fmt.Sprintf.text`, once for each function that makes such a text, and `vergo verify` prints it below the results of rules. `strconv.Itoa` is still translated from its Go source.

## What the proofs establish

* **Key** returns the tenant, a colon and the name. Two keys are equal only for the same tenant and name, if no tenant has a colon.
* **Same** compares two formatted numbers, and is true exactly when the numbers are equal.
* **Next** wraps around before it formats the number.

The contracts cover linux/386 and linux/amd64.

## Rules

`vergo verify` proves rules such as these by itself:

```go
func RuleKeyPrefix(t, n string) bool  { return strings.HasPrefix(Key(t, n), t+":") }
func RuleLabelDistinct(a, b int) bool { return a == b || Label(a) != Label(b) }
```

It also finds a failing input for the rule that two cache keys are always different: the names `":"` and `""` give the same key as `""` and `":"`.

A rule that ends in `strings.HasSuffix(Key(t, n), n)` first stayed unproved, because the model lets the joined text be longer than Go allows. It is proved now. See [milestone 94](milestone-94.md#rules-about-joined-texts).

## How it works

The IR has one new operation, `decimal`, for the text of a number. Validation checks that its argument is a whole number and that the function states the assumption, for restored IR too. The wire version is the same, and so are the 64 frozen models.

## Remaining rejections

| Probe | Use |
|---|---|
| Padded, Quoted | A width such as `%02d`, and other verbs such as `%q` |
| Flag | A Boolean or another type of argument |
| Named, Shouted | A type whose `String` or `Format` method fmt would call. `%d` of a type with a `String` method is accepted |
| Failed | The message of an error |
| Chosen, Missing, Mismatch | A format or a list of arguments that is not constant, and verbs that do not fit the arguments |

A text that only goes into an error or a panic can have [any verb](milestone-91.md#panics).

## Effect on the benchmarks

The number of accepted functions on the [32-module benchmark](../../module-coverage.md) rises from 910 to 929 of 5,476. Lean checks the models of all 19 on both widths. The [rules benchmark](../../rule-coverage.md) has three new rules.

## Checks

The oracle compares 202 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. A separate test compares 10,000 rows of numbers of four types with the `fmt.Sprintf` that runs it. Each target has a source challenge that the frozen contract rejects. Eight true rules are proved automatically and two false ones are not.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'Sprintf|ForgedDecimal'
go test -count=1 ./cmd/vergo -run 'TestConformance/m92|TestSprintfRules'
```
