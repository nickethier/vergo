# Milestone 94 — Follow functions that code passes as values
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m94_functions/probes.go) · [Rejected functions](../../../testdata/conformance/m94_functions/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m94_functions/verify/) · [Conformance suite](../../../testdata/conformance/m94_functions/suite.yaml) · [Differential test](../../../internal/core/function_values_test.go) · [Rules](../../../cmd/vergo/prove_functions_test.go)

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
| Literals that change a number, text or slice around them | `each(xs, func(x int) { total += x })` |
| Generic helpers, your own or from `slices` | `slices.ContainsFunc(ids, func(x int) bool { … })` |

`WithRegion` itself stays rejected as a starting point, and so does a function that takes any function at all. They work in a caller or a [rule](../../rules.md) that says which function it is.

## How it works

For each call that passes a known function, Vergo makes a copy of the called Go function in which that function is fixed. The values that a literal or method value keeps become ordinary parameters. A call of the function value becomes a direct call, and a loop over a known list of functions is written out. The copy is ordinary typed Go. It then goes through the same translation, validation and proof steps as any other function.

There is no new operation in the IR, no new trusted assumption and no change to the 64 frozen models. Vergo tries a copy only after its other models have failed, and only for code that passes functions.

The copy keeps what Go does in these cases:

* Go evaluates a method's receiver when the method value is made. **Copied** changes its variable afterwards, and the call still sees the old value. A method value of a nil pointer panics there, not at the call.
* A literal shares the variables around it. **Late** changes a variable after it makes the literal, and the call sees the new value.
* Arguments run from left to right. **Order** calls the same counting method in three arguments, one of which makes a function.
* Each pass of a loop has its own variables. **Passes** counts from 0 again in every pass.
* If Go leaves the order open, as in **Unordered** and **Mixed**, Vergo rejects the function.

### Variables that a literal changes

The literal in `each(xs, func(x int) { total += x })` changes a variable of the function around it. The copy keeps such variables in one local struct and gives the literal its address. Vergo already follows a struct that a function lends to others, also in loops, so nothing below the copy changed.

One struct is enough for a variable that is declared in a loop. Its declaration sets the field again in each pass, and Vergo follows no function that outlives the pass.

This check found a flaw in how Vergo decides which reads Go orders against a call. A name in a copy can be longer than in the source, and then seemed to contain the code after it. **Hidden** has such a name. Vergo now takes the later of two such pieces of code.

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

Rules about literals that change variables are proved too:

```go
func RuleHighestOffer(offers []int, i int) bool {
	return i < 0 || i >= len(offers) || offers[i] <= HighestOffer(offers)
}
```

The proof search for loops now also guesses facts about the fields of a struct that the loop changes. `RuleCountAbove` needs that: the count is never more than the number of prices seen.

A rule that loops over the elements that a function kept in a filter, such as `RulePricesUpTo`, stays unproved. The same rule about a filter without function values does too.

### Rules about joined texts

A mailer's address ends with its host:

```go
func RuleAddressEndsWithHost(user, host string) bool {
	return strings.HasSuffix(NewMailer(WithHost(host)).Address(user), "@"+host)
}
```

`strings.HasSuffix` compares lengths. The rule is true only because Go can make the joined text, so that its length fits in an `int`. Vergo's models have always assumed that, and `vergo verify` prints it for every rule that joins texts: "Intermediate string and byte lengths fit target int." The proofs could not use it until now.

Vergo now finds the texts that every run of a rule joins before it can panic, branch or return. The contract of the rule then says that the length of each fits in an `int`. This adds no assumption to the printed list. A text that only some runs join adds nothing, because the other runs do not depend on it.

Rules with `strings.HasSuffix`, `strings.HasPrefix`, `strings.TrimSuffix` and `strings.TrimPrefix` on joined texts are proved this way. `TestJoinedTextRules` has nine true ones and four false ones.

## Remaining rejections

| Probe | Use |
|---|---|
| Total | A literal that changes a named result |
| Numbers | A function that is returned and keeps a count between its calls |
| Chosen | A function that depends on a branch |
| Kept | A function in a struct field |
| Several | A function that is returned beside another result |
| Recursive | A literal that calls itself |
| Unknown | A function that the caller chooses |
| Absent | A call of a nil function |

A literal that changes a variable from the header of a loop, `if` or `switch`, a list whose elements are assigned one by one, a function in a package variable and a label on a loop over functions are rejected too. So is a literal that is kept after the pass of such a loop that made it, if it changes a variable of that pass.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) has 11 new rules about functions as values. Vergo proves 9, finds a failing input for one that is false, and leaves one unproved. In total it settles 101 of 112 rules, up from 91 of 101.

The [32-module benchmark](../../module-coverage.md) rises only from 929 to 930 of 5,476 functions. Its functions that use function values mostly take a function that their caller chooses, so they have nothing to follow until someone calls them. The gain is for rules and for code that calls such functions. Scan takes as long as before on the three modules that we timed.

Rules about joined texts and about literals that change variables came later, with seven more rules in the benchmark. Vergo proves six and finds the failing input for the false one. The number of accepted functions in the 32 modules did not change: the functions there that change a variable from a literal also use something else that Vergo rejects.

## Checks

The oracle compares 445 compiled Go observations of 32 functions per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each target has a source challenge that the frozen contract rejects. Three groups of rules, with 26 true and 10 false ones, are proved or rejected automatically.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'FunctionValues'
go test -count=1 ./cmd/vergo -run 'TestConformance/m94|TestFunctionValueRules|TestSharedVariableRules|TestJoinedTextRules'
```
