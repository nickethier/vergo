# Milestone 122 — Every blocker of a rule
Historical, not current behavior.

[Search](../../../internal/core/every_blocker.go) · [Changes to the code](../../../internal/core/blocker_changes.go) · [Tests](../../../internal/core/every_blocker_test.go) · [Guide](../../rules.md#list-the-rules)

Vergo names one reason when it cannot model a rule. Real code often has several in a row, so lifting the first one mostly leads to the next. `vergo rules --all-blockers` now lists them all, in the rule and in the code that it reaches. `vergo scan --all-blockers ./pkg:Func` does the same for a function.

## How it works

The compiler stops at the first thing without a model, and what it says about one instruction depends on the code around it. A second analysis that looks at each instruction on its own is therefore often wrong. That is how the older estimate works, which `vergo scan --all-blockers ./...` still uses for whole packages because it is quick.

The search asks the compiler itself, again and again:

1. It takes the error and finds the expression or statement that it is about.
2. It puts a hole in its place, which is a call that can return any value of the type. Calls inside the expression become arguments of the hole, so that the compiler still looks at them.
3. It asks the compiler about the changed code. If the error is gone, it notes the blocker and goes on with the next error. If not, it takes out a larger piece: the expression around it, the statement, all uses of a variable, or the call that led there.

It ends when the compiler accepts what is left. The list is then complete, in the sense that Vergo can model the function without the code on it.

A parameter or result without a model stops the compiler before it looks at the body. The search then declares the function again without it. A function whose calls all disappeared gets a search of its own, and its blockers are marked, because the compiler might accept it with the arguments of those calls.

## Limits

- One reason can hide another in the same expression. The list then has only the first.
- Inside a library the search goes past at most a few reasons for each call.
- It stops after half a minute for one rule or function, and says that there can be more.
- The code that uses a value without a model often has no model for the same reason. The search leaves it out if the value came from a variable that lost it.

## No effect on proofs

The changes are to the syntax in memory, and only after Vergo has the results for all rules. The model of changed code is dropped. The normal path never creates the package that has the holes, and only a program with that package gets the looser checks.

## Faster scans of projects with generated code

`vergo scan` used to check functions in generated files and then leave them out of its totals. It now only counts them. `--generated` checks them as before, and so does naming one function. Rules can still call generated code.

What Vergo finds out about a function or a type is also kept for the rest of the scan in more places, and what it makes for one function alone is dropped once that function has its result. These changes leave the results as they were: with `--generated`, the reports for cobra, semver, uuid, prometheus/common and grpc have the same candidates and the same blockers. The scan also collects garbage more often, which costs a little time and saves memory. `GOGC` in the environment overrides that.

Measured with `vergo scan --json ./...` on grpc v1.75.0, where 1,931 of 5,663 functions are generated:

| | Before | After |
|---|---|---|
| Time | 99 s | 64 s |
| Largest amount of memory in use | 3.0 GB | 2.4 GB |
| Memory allocated in total | 29.2 GB | 19.3 GB |
