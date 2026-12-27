# Working with Vergo in this project

<!-- Written by vergo setup. To get the guide for a newer Vergo, delete this file and run vergo setup again. -->

This guide is for coding agents, and for the people who work with them. Vergo checks that Go code follows a written rule for every input, not only for the inputs a test tries.

## Who owns what

- **The person owns the rules.** A rule says what the code must do. Rules are the functions named `RuleXxx` in `_test.go` files, and the `contract` files listed in `vergo.yaml`.
- **You own the proof.** That means getting the code to follow the rule, and writing the `proof` files listed in `vergo.yaml`.

**Never weaken a rule to make a check pass.** A green check on a weaker rule says that something is safe when it is not. Without the person's explicit approval, do not:

- edit, rename or delete a rule or a contract
- return `true` for more inputs, narrow an input's type or add an assumption
- remove a target or a platform from `vergo.yaml`, or select fewer rules in CI
- change what the code does only to satisfy a rule that looks wrong

If you think a rule is wrong, stop. Show the person the rule, the input that breaks it and the change you suggest, and let them decide.

## Check your work

Run these in the module after you change a rule or the code it calls.

| Command | What it tells you |
| --- | --- |
| `vergo rules` | Which rules exist, and which ones Vergo can model |
| `vergo try` | An input that breaks a rule, if it finds one. It needs no Lean |
| `vergo verify ./...` | Whether each rule holds for every input |
| `vergo verify` | Whether the targets in `vergo.yaml` hold. Skip it if there is no `vergo.yaml` |

Add `--json` for output that is easier to parse, and `-run REGEXP` to `rules`, `try` and `verify` to select rules by name. `try` and `verify` run this project's code.

## What to do with each result

- **`proved`:** done. Pass on any warning, because a proved rule can still say too little.
- **`broken`:** Vergo found a real input that breaks the rule. Fix the code, and keep the input as a test with `vergo try -run '^RuleXxx$' -save`. If the code is right and the rule is not, ask the person.
- **`unproved`:** Vergo found no failing input and no proof. This does not mean that the code is wrong. Say so plainly, and never report the rule as proved. The output gives the reason. A small refactor that keeps the behavior, such as moving a decision out of a loop into its own function, can help.
- **`blocked`:** Vergo cannot model the rule or something it calls, so there was no attempt at a proof. `vergo try` still tests it. Report it like an unproved rule.
- **A Lean error in a `proof` file:** the message shows the goal that is left. Change the proof, not the contract. Vergo rejects proofs that use `sorry`, `native_decide` or new axioms.

## Suggest a new rule

Suggest a rule where a mistake would be expensive: a limit, a permission, a price, a state change. Write what must be true, not a copy of the code. The person decides whether it is right.

```go
// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, amount uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
```

A rule takes at least one input, returns a single `bool`, and lives in a `_test.go` file. Go arithmetic in a rule wraps around like any other, so compare without adding where you can.

## Test a service against a model

For a protocol, a queue or a service that must survive crashes and lost messages, a rule about one function is not enough. A [Quint](https://quint-lang.org) model in a `.qnt` file says which steps can happen and what must stay true. Vergo runs the same steps against the Go code.

- **The person owns the model**, its invariant and the variables that the test compares. Do not weaken them, or remove a coverage requirement, to make a check pass.
- `vergo setup -quint` installs Quint. Ask the person first.
- `vergo connect -spec FILE -invariant NAME` writes the Go test for a model and adds both checks to `vergo.yaml`. Fill in each `TODO`. Read the state back from the code, and never compute it in the test. `-omit a,b` leaves out variables that only the model has. Ask the person before you use it.
- `vergo verify` shows the steps that lead to a difference. Either the code or the model can be wrong. If you think it is the model, ask the person. After a fix, `vergo regress add` keeps the steps as a test.
- A pass covers the runs that were tried. It is not a proof. Pass on any action listed as never tested.

More: [Quint testing](https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md)

## If Lean is missing

`vergo setup` installs the version Vergo needs. It is a large download, so ask the person first, then run `vergo setup -yes`.

More: [Go rules](https://github.com/nickethier/vergo/blob/main/docs/rules.md) and [Lean contracts and proofs](https://github.com/nickethier/vergo/blob/main/docs/modules.md)
