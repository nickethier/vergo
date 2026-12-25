# Milestone 94 — Follow functions that code passes as values

[Go functions](../../testdata/conformance/m94_functions/probes.go) · [Rejected functions](../../testdata/conformance/m94_functions/rejected.go) · [Contracts and proofs](../../testdata/conformance/m94_functions/verify/) · [Conformance suite](../../testdata/conformance/m94_functions/suite.yaml) · [Differential test](../../internal/core/function_values_test.go) · [Rules](../../cmd/vergo/prove_functions_test.go)

Go code often passes a function to another one: a method, as in `decode(r.ReadByte)`, functional options, as in `New(name, WithRegion("eu"))`, or a list of checks. Vergo rejected most of these. Now it follows a function value when the code shows which function it is.

## What works

| Shape | Example |
|---|---|
| A method as a value | `ReadPair(tape.Next)` |
| Functional options, also nil ones and options made of others | `NewMailer(WithHost(h), Insecure())` |
| A list of functions, written in the call or built with `append` | `checkAll(name, NotBlank, ShorterThan(40))` |
| A function that returns a function | `offset(3)(x)` |
| A default for a function that is nil | `if less == nil { less = natural }` |
| Literals that read variables around them, or change a struct | `func(m *Mailer) { m.host = host }` |
| Generic helpers, your own or from `slices` | `slices.ContainsFunc(ids, func(x int) bool { … })` |

`WithRegion` itself stays rejected as a starting point, and so does a function that takes any function at all. They work in a caller or a [rule](../rules.md) that says which function it is.

## How it works

For each call that passes a known function, Vergo makes a copy of the called Go function in which that function is fixed. The values that a literal or method value keeps become ordinary parameters. A call of the function value becomes a direct call, and a loop over a known list of functions is written out. The copy is ordinary typed Go. It then goes through the same translation, validation and proof steps as any other function.

There is no new operation in the IR, no new trusted assumption and no change to the 64 frozen models. Vergo tries a copy only after its other models have failed, and only for code that passes functions.

The copy keeps what Go does in these cases:

* Go evaluates a method's receiver when the method value is made. **Copied** changes its variable afterwards, and the call still sees the old value. A method value of a nil pointer panics there, not at the call.
* A literal shares the variables around it. **Late** changes a variable after it makes the literal, and the call sees the new value.
* Arguments run from left to right. **Order** calls the same counting method in three arguments, one of which makes a function.
* If Go leaves the order open, as in **Unordered**, Vergo rejects the function.

## What the proofs establish

* **Host** returns the name, a dot and the region that the option sets.
* **Limit** uses an option that replaces a negative limit by 0, and one that is made of another option.
* **Order** and **Copied** give the result of Go's evaluation order.

The contracts cover linux/386 and linux/amd64.

## Rules

`vergo verify` proves rules such as these by itself:

```go
func RuleMailerHost(host string) bool { return NewMailer(WithHost(host)).Host() == host }

func RuleShortTapeFails(data []byte) bool {
	t := &Tape{data: data}
	_, err := ReadPair(t.Next)
	return (err != nil) == (len(data) < 2)
}
```

Two gaps in the automatic proofs showed up on the way and are closed. A rule that is already settled when its functions are unfolded is now reported as proved. A rule about a slice that is written out in the code, such as `[]byte{a, b}`, looks its elements up before it splits into cases.

A rule that loops over the elements that a function kept in a filter, such as `RulePricesUpTo`, stays unproved. The same rule about a filter without function values does too.

## Remaining rejections

| Probe | Use |
|---|---|
| Sum | A literal that changes a number, string or slice around it |
| Numbers | A function that keeps a count between its calls |
| Chosen | A function that depends on a branch |
| Kept | A function in a struct field |
| Several | A function that is returned beside another result |
| Recursive | A literal that calls itself |
| Unknown | A function that the caller chooses |
| Absent | A call of a nil function |

A list whose elements are assigned one by one, a function in a package variable and a label on a loop over functions are rejected too.

## Effect on the benchmarks

The [rules benchmark](../rule-coverage.md) has 11 new rules about functions as values. Vergo proves 9, finds a failing input for one that is false, and leaves one unproved. In total it settles 101 of 112 rules, up from 91 of 101.

The [32-module benchmark](../module-coverage.md) rises only from 929 to 930 of 5,476 functions. Its functions that use function values mostly take a function that their caller chooses, so they have nothing to follow until someone calls them. The gain is for rules and for code that calls such functions. Scan takes as long as before on the three modules that we timed.

## Checks

The oracle compares 346 compiled Go observations of 22 functions per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each target has a source challenge that the frozen contract rejects. Ten true rules are proved automatically and four false ones are not.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'FunctionValues'
go test -count=1 ./cmd/vergo -run 'TestConformance/m94|TestFunctionValueRules'
```
