# Milestone 137 — Rules about sessions, contexts and stores
Historical, not current behavior.

[Example](../../../testdata/rules/shop/visitors.go) · [Its rules](../../../testdata/rules/shop/visitors_test.go) · [Rule tests](../../../cmd/vergo/prove_visitors_test.go) · [How it works](../../../internal/core/unfold.go) · [Comparison with real Go](../../../internal/core/unfold_test.go) · [Compared functions](../../../internal/core/testdata/unfolded) · [Loops that fill a map](../../../internal/core/order_writes.go) · [Base64](../../../internal/core/base64_text.go) · [Comparing errors](../../../internal/core/error_equality.go)

```go
func RuleVisitorReadsBack(language, name, value string) bool {
	vs := NewVisitors(&oneVisitor{language, true})
	ctx, _ := vs.Load(context.Background(), "t")
	vs.Put(ctx, name, value)
	return vs.Text(ctx, name) == value && vs.Changed(ctx)
}
```

`Load` asks a store, makes a struct with a lock and a `map[string]any`, and puts a pointer to it into the context. `Put` takes the pointer out again and writes to the map. Web code often looks like this, and no rule about it had a model before, because Vergo follows a pointer only where it can see all its names in one function.

## Rules as plain code

If nothing else gives a rule a model, Vergo now runs the rule with unknown inputs and writes down what it does as plain Go. Calls are replaced by the code of the function. Each field of a struct that the rule makes becomes a variable. Everything whose value is known on the way disappears: pointers, contexts, closures, locks, and interfaces that hold a value of the rule. For the rule above, a map, a flag and two reads of the map are left. The rest of Vergo then treats this code like any other.

This covers:

* pointers that go through helpers, contexts, interfaces, lists and closures, and writes to them
* `context.WithValue` and `Value`, also with a pointer as the value
* stores, codecs and clocks that the rule makes, with any argument and result
* `defer`, locks and `sync.Once` of structs that the rule makes

Where two ways through the code leave a pointer with different targets, the code after them is written once for each way. Limits on the number of ways and on the size keep this short, and a rule beyond them stays without a model.

The rule must make the struct, the store and the context itself. So a proof with a store such as `oneVisitor` holds for this store and for all inputs of the rule. It says nothing about another store. Pass its answers in as inputs of the rule to cover more of them.

## More loops, checksums and errors

* A loop over a map may fill another map of the function, or a list that the function sorts next, if the order makes no difference.
* `EncodeToString` of the four encodings of package base64 has a model.
* `err == want` works if the rule makes one of the two errors, or if one of them is a package variable.

One wrong model came up on the way: a rule could use a table of package unicode as a constant although other code of the module replaces it. Vergo now notices such code.

## Checks

A wrong step here could prove a false rule, so the written code is compared with the original as compiled Go. The test holds about 280 functions, chosen to go wrong: two names for one struct, writes in the middle of an expression, deferred calls after a panic, closures in loops, lists that share memory. Each one runs with 400 inputs in both versions. Reviews with these functions and about 30,000 generated ones found 27 kinds of mistakes before the merge, and all are fixed or refused. One of them, a nil interface compared with a nil pointer, could prove a false rule. Go leaves the order of some operands open, and there Vergo refuses the rule.

No assumption is new. Rules with contexts state the one from [milestone 125](milestone-125.md).

## Limits

* A pointer to a struct of the rule cannot go to code that Vergo does not know, into a map, or into a list whose length depends on an input.
* `goto`, `select`, goroutines, `recover`, and a function that calls itself more than a few times are refused in this step.
* `err == want` stays refused if both errors are unknown, because `==` can panic then.
* Vergo has a model for a rule that says that the keys of a map come out sorted, but often no proof.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestUnfolded'
go test -count=1 ./cmd/vergo -run 'TestVisitorRules'
```
