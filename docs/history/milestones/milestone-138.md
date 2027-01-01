# Milestone 138 — Schedulers and messages
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m138_schedules/probes.go) · [Rejected functions](../../../testdata/conformance/m138_schedules/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m138_schedules/verify/) · [Conformance suite](../../../testdata/conformance/m138_schedules/suite.yaml) · [Random numbers](../../../internal/core/random_numbers.go) · [Chained calls](../../../internal/core/made_pointers.go) · [Helpers](../../../internal/core/changed_lists.go) · [Guide](../../modules.md#helpers-that-change-a-list)

Rules about a scheduler for jobs and a library for DNS messages were `blocked`, because Vergo rejected how their code is built. The same shapes are common in other services:

| Shape | Example |
|---|---|
| A struct that gets its methods from an interface | `type Job struct { schedule; name string }`, then `job.next(now)` |
| A random number | `low + rand.N(high-low)` |
| A function that returns a list of functions | `for _, check := range policy.Checks()` |
| A helper that changes a list of its caller | `func unique(in []int) []int { slices.Sort(in); return slices.Compact(in) }` |
| `copy` inside a list, or into a new one | `copy(xs[i+1:], xs[i:])`, `copy(out[copy(out, a):], b)` |
| A sort of a part of a list | `sort.Strings(names[1:])` |
| Many branches in a row | `if b&0x80 != 0 { types = append(types, base) }`, once for each bit |
| Calls that pass on a pointer to a new struct | `new(Message).ReplyTo(req).Note("late")` |

All of them now work, within the limits below.

In a trial with rules for two public modules, a job scheduler and a DNS library, seven rules were `blocked` before. Vergo now has a model for each of them. None is proved within two minutes yet.

## How it works

Most of this is a copy of the Go code, as in [milestone 116](milestone-116.md). The copy is ordinary typed Go and goes through the same translation, validation and proof steps as any other function. Vergo tries it only if a function has no other model, so earlier models stay as they are.

**Interfaces in a struct.** The method `next` is unexported, so Vergo lists all types that a `schedule` can hold. A `Job` is one of them, because it has the method too. So a `Job` could hold a `Job`, which has no finite model, and the field was left out. Now `Job` stays in the list, but the model does not say what is in it. Vergo rejects a call of `next` unless the code shows that the field holds another type.

**Random numbers.** The model takes any number from outside and moves it into the range that Go documents. For `rand.IntN(n)`, that is `min(max(x, 0), n-1)`, after a panic if `n` is not positive. Every number in the range can come out, and each call gets a new one. This works in rules only, because a Lean contract has no way to say what a call returned.

**Lists of functions.** The code of the function goes before the statement with the call, so the copy knows which functions are in the list. Each call has that code again, with new variables and a new list.

**Helpers.** A model of a function has only its results, so the caller would not see that a helper changed its list. The copy has the code of the helper in place of the call, with one name for the list. A call of `copy` becomes appends that stay in the same memory. A rule may also change a list that it gets, which its copy does in a list of its own.

**Branches.** The model repeats the code after a branch for each way through it. Eight branches in a row make 256 copies. If a model gets too large, the code after a branch moves to a function of its own, which gets the variables that it reads and returns those that it sets. The model then grows with the number of branches.

**Chained calls.** The copy declares a variable for the new struct, runs each step before the statement, and uses the variable for every name of the struct. That is right only if a step always returns the same pointer: its receiver, one parameter, or a struct that it made.

## What the proofs establish

* **NextRun** returns the last time plus the step, or -1 without a positive step, for all numbers whose sum fits.
* **FirstProblem** goes through a list of checks that another function returned. It names the first one that fails, for all inputs.
* **Joined** returns the elements of both lists in order, for all lists that fit into memory.
* **RecordTypes** returns exactly the types whose bits are set, for each value of a group with one byte.
* **Answered** passes a question to a new message. The answer has its number, its code and only the first question, for all numbers and up to three names.

The contracts cover linux/386 and linux/amd64. For each, the suite changes the code and checks that the proof fails.

## Why this is sound

* **SharedPlan** has two jobs with one schedule and changes it between two calls. The change shows in both, so it is rejected. **Nested** puts a job into a job.
* **SecondAppend** appends to one list of functions twice. The list has room, so the second append overwrites what the first one added. **SharedRoom** does the same with numbers and many branches, and **SharedNotes** with the lists of two messages.
* **ChangedLater** changes a list of functions after another function got it.
* **AlreadyFirst** compares `xs[0]` with the first element of `order(xs)`, which sorts `xs`. Go does not say whether it reads `xs[0]` before or after the call. **BesideCall** does this with a field.
* **SortSees** and **SetBySelf** pass a function that reads the list while its elements change.
* **MaybeNil** calls a method that returns its receiver on one path and nil on the other.

`internal/hunt` compares models with compiled Go on 386 and amd64. Six new packages in [its test data](../../../internal/hunt/testdata), `schedules`, `returned`, `branches`, `helpers`, `chained` and `joined`, have more than 600 functions for this. Many of them are cases that Vergo has to reject. `joined` has functions that need several of the copies at once.

The work also found wrong models in code on the main branch that no release contains. In each, a change to a list was missing under a second name or after the list was replaced:

* A loop changes the list of `q` after `q := *p` or `q := p`, where `p` comes from a call. Vergo left `p` as it was.
* A helper changes the list of a struct that another variable shares, as in `f(&Box{items: xs})` followed by a read of `xs`, or after `q := *p`.
* A function replaces its parameter with a new list, changes that and passes it on with a function. Vergo passed the old list.

A separate change fixed them: Vergo now rejects the first two and has the right model for the third. The functions are in [the test data](../../../internal/hunt/testdata/found), so that the comparison covers them from now on.

## What Vergo assumes about random numbers

There is one new assumption. `vergo verify` prints it after the results if a rule calls such a function, and lists it under `assumptions` with `--json`:

> The functions of math/rand and math/rand/v2 that the code calls return a number in the range that Go documents, and panic as documented if a limit is not positive. Each call can return any number in this range, unrelated to all other calls. They change nothing else that the checked code uses. The proof says nothing about how likely a number is.

So a proof holds for every number that a call can return. It cannot use that two calls return the same, that a result is rare, or that every value comes up at some time.

[Tests](../../../internal/core/random_numbers_test.go) compare this with real Go. They call each function many times, with limits from 0 to the largest number of the type, and check three things: Go stays in the range and panics when the model does, the model returns the number that Go returned if it gets that number from outside, and it stays in the range for any other number. A sample cannot show that Go never leaves the range, so this remains an assumption.

## Rules of the example shop

Six new files in the [example shop](../../../testdata/rules/shop) use these shapes as in a service: [nudges](../../../testdata/rules/shop/nudges.go) for unpaid orders, [redelivery](../../../testdata/rules/shop/redelivery.go) with random pauses, [shifts](../../../testdata/rules/shop/shifts.go), [gifts](../../../testdata/rules/shop/gifts.go), [rotas](../../../testdata/rules/shop/rotas.go) and [inquiries](../../../testdata/rules/shop/inquiries.go). Vergo accepts all of their rules.

With five minutes for each rule, `vergo verify` settles most of them:

| File | Proved | Not proved |
|---|---|---|
| nudges | All true rules, such as that a nudge keeps its limit and that sending abroad costs more | |
| redelivery | All true rules: each pause is in its range, the attempts end, the winner takes part, and a share of 0 or 1 means none or all | |
| shifts | All true rules, such as that shifts start in order and that no minor works at night | |
| gifts | The price of paper, the box that hides the bag, and codes that are cut off or empty | `RuleGiftPriceNotNegative`, about all sums of 12 options |
| rotas | Delivery days are sorted, a rota is in order, inserted names are found, a new name leaves the old list as it was, and keys join | `RuleDeliveryDayAdded` and `RuleOpeningDaysInMonth`, about elements after a sort and `slices.Compact` |
| inquiries | A refusal has no answer, both names mean one message, an inquiry keeps its number, and limits and ranges of a query | `RuleAnswerRepeatsQuestion`, with a list of questions of any length, and `RuleQueryText`, about the length of joined words |

Seven rules are false on purpose, and `vergo verify` finds an input that breaks each of them. Two of them are about random numbers: that two pauses are the same, and that the first customer wins. The [list of rules](../../../testdata/rules/rules.yaml) says why each one is false.

## Model boundary

| Probe | Use |
|---|---|
| SharedPlan | A change to the value behind the interface of two structs |
| Nested | A struct that gets its method from another struct of its own type |
| BesideCall, AlreadyFirst | A read beside a call that changes what it reads |
| SecondAppend, SharedRoom, SharedNotes | Two appends to one list |
| ChangedLater | A change to a list of functions that another function has |
| SortSees, SetBySelf | A function that reads a list while a helper changes it |
| MaybeNil | A step that returns its receiver or nil |

These stay unsupported too:

- The methods of a `*rand.Rand`, whose source the code can choose, `rand.Perm`, `rand.Shuffle` and random numbers in a function with a Lean contract.
- A function that returns a list of functions in more than one place, beside another result, or after a loop that fills it.
- A pointer to a new struct that the code also puts into a list or a field, and then uses by both names.
- A rule with a helper that changes one of two lists of the same type, because the two could share memory.
