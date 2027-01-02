---
name: vergo
description: Check Go code against written rules for every possible input, and Go services against Quint models. Use before you change a RuleXxx function in a _test.go file, code that such a rule calls, a contract or proof listed in vergo.yaml, or a .qnt model. Also use to run vergo, to act on its results, to prove or formally verify Go code, and to suggest rules for code where a mistake is expensive, such as limits, permissions, prices, parsers and state changes.
---

# Work with Vergo

The experimental `contract` package supplies specification markers. A `ContractF` declaration in a test file can target `F` or select another function with a leading `c.For(target)`. Alternatively, put a leading `if contract.Spec` block with a local `var c contract.C` and named results in the target. Use only one form per target. The marker calls perform no runtime checks. Do not count discovery as a proof or as coverage by a Rule.

Vergo checks that Go code follows a written rule for every input, not only for the inputs a test tries. A rule is a Go function named `RuleXxx` in a `_test.go` file that returns `true` when the code is right.

The person you work for may not know formal verification. They must be able to trust what you report without learning it.

For explicitly requested scalar proofs, use `vergo prove -policy native -run REGEXP .` for Go-only checking. Choose `lean`, `both` or `replay` only as requested. Keep the standard verification path for existing projects. Report missing checks and model witnesses separately. Only use `-confirm-go` on trusted packages. A scalar receipt is separate from ordinary verification status.
For repeated checks from the module root, use `vergo prove -watch --json -policy native .` and send `check` on its own line. Inspect each response status.

Use the experimental contract workflow only on request. Put `--contracts` first after `status`, `try` or `verify` and select packages explicitly. Report external boundaries, gaps and domain viability. Run `try` only on trusted code. A sample or inventory is not a proof. Contract verification remains outside production receipts.

Use `status --contracts --safety` for an independent operation inventory, or `verify --contracts --safety` to check those implications. Report the entry assumptions and any unsupported operations. This does not verify caller requirements or function results.

Use `status --contracts --suggest` for advisory safety conditions. Discuss local guards and affected callers before proposing changes. Only the user decides which conditions to adopt.

Local range markers and versioned storage checks are experimental model interfaces only. The scalar CLI does not verify general loops, arbitrary mutation or recursive summaries.

For a helper that forwards a request struct to an interface method, keep the concrete receiver visible at the call site. Read-only pointer fields can be modeled. Check nil and shared pointers, and report any blocked write or escape.

## Who owns what

**The person owns what must be true. You own getting there, and saying honestly how far you got.**

| You own, without asking | The person decides |
| --- | --- |
| Running the checks after you change a rule or the code it calls | What a rule, contract or model says, once they have accepted it |
| Code that follows the rules | What to do when a rule and the intended behavior disagree |
| Proofs, and refactors that keep the behavior and help a proof | Whether a new assumption or a narrower input is acceptable |
| Drafting new rules and showing that they can fail | Whether a rule you drafted says what they mean |
| Keeping each failing input as a test | Which checks CI requires |
| A report of what is proved, what is not, and what was assumed | Downloads, such as Lean and Quint |

**Never weaken a check to make it pass.** A green check on a weaker rule says that something is safe when it is not. Without the person's explicit approval, do not:

- edit, rename or delete a rule, contract or model that they have accepted
- return `true` for more inputs, narrow an input's type or add an assumption
- remove a target or a platform from `vergo.yaml`, or select fewer rules in CI
- change what the code does only to satisfy a rule that looks wrong

Treat every rule that was there before your task as accepted. If you think one is wrong, leave it as it is. Show the person the rule, the input that breaks it and the change you suggest, and go on with work that does not depend on the answer.

**A request can contradict a rule**, such as "allow 80% off" when a rule says that a customer pays at least half. The request does not count as approval to change the rule, because the person may have forgotten it. Leave both the rule and the code it checks as they were, say which rule stands in the way, and offer the choices.

## When you change code

1. Run `vergo rules` to see the rules, and find those that call the code you will change.
2. Make the change.
3. Run `vergo try`. It looks for an input that breaks a rule, takes seconds and needs no Lean.
4. Run `vergo verify ./...`. It proves the rules for every input. A rule can take a few minutes, so use `-run REGEXP` to select those you need while you work.
5. If the module has a `vergo.yaml`, also run `vergo verify` without arguments. It checks the targets in that file.

`try` and `verify` run this project's code. Every command accepts `--json`. If a command is missing, `vergo help` lists what this version has.

## What to do with each result

- **`proved`:** done. Pass on every warning and every line that starts with `Assumes:`.
- **`broken`:** Vergo found a real input that breaks the rule. If your change caused it, fix the code. If the bug was there before, tell the person. Fix it if they asked you to work on that function, also when they only asked for a rule about it and it is clear what the code should do. Before you fix it, run `vergo try -run '^RuleXxx$' -save` to keep the input as a test. If the rule is what may change, do not save the input.
- **`unproved`:** there is no failing input and no proof. The code can still be right. Read the reason, then see [how to help a proof](references/rules.md#when-a-rule-stays-unproved). If it stays unproved, say so. Never report it as proved.
- **`blocked`:** Vergo cannot model the rule or something it calls, so it did not look for a proof. `vergo try` still tests it. Report it like an unproved rule. `vergo rules --all-blockers -run '^RuleXxx$'` lists everything in the way, which shows whether a small change to the code would help.
- **`passed`** from `vergo try` is a test result, not a proof.
- **`barely tested`** from `vergo try` means that almost every input left the rule at an early `return true`. Do not report it as passed. Take simpler inputs and build a valid value from them inside the rule, or raise `-n`.

## When you add a rule

Suggest rules where a mistake is expensive and tests rarely reach the case. `vergo scan` suggests a few. Choose by what a bug would cost, not by what is easy to prove. A rule that Vergo cannot prove is still useful, because `vergo try` tests it without Lean. Code that only moves data or calls other services rarely needs one.

1. Say in one sentence what must be true, in the project's own words. Put it above the rule as a comment.
2. Write the rule from that sentence and not from the code, or it repeats the code's mistakes. [Write rules](references/rules.md) shows shapes that work well.
3. Run `vergo try`. If your draft breaks, suspect the code first. If the draft is what is wrong, correct it and say so in your report.
4. Show that the rule can fail. Put a likely bug in the code, such as `<` for `<=` or a missing check, and run `vergo try -run '^RuleXxx$'`. It must report `broken`. Then undo exactly that edit and run it again. If the rule has already found a real bug, that is enough.
5. Run `vergo verify -run '^RuleXxx$' ./...`.
6. Ask the person whether the sentence is what they mean. Until they say yes, call it a draft.

## What to report

Write for someone who has never used Vergo:

- each rule as a plain sentence, with its result
- for a broken rule, the input and what goes wrong with it, with everyday numbers if Vergo's input is an odd one
- what is not proved, and why
- what the proofs assume, and which rules are drafts that the person has not confirmed
- any rule, contract, model or `vergo.yaml` entry that you changed, with the reason

A proof covers the rule, not the whole program. Do not say that code is "verified" or "correct". Say which rule holds. A rule about one call says nothing about two calls at the same time, or about code that ignores the result. Mention that when it matters for what the person asked.

## More

- [Write rules, and help Vergo prove them](references/rules.md)
- [Test a service against a Quint model](references/models.md), for a protocol, a queue or anything that must survive crashes and lost messages
- [Contracts and proofs in Lean](references/lean.md), only for what a Go rule cannot say

If `vergo` is not installed, `go install github.com/nickethier/vergo/cmd/vergo@latest` gets it. If Lean is missing, `vergo scan`, `rules` and `try` and tests against Quint models still work. Only proofs need it, and `vergo setup` installs it. That is a download of about 390 MB, so ask the person first, then run `vergo setup -yes`. To warm the proof library in CI, run `vergo setup -yes -guide=false` inside the module with its current rules. Other variants build on demand. Inspect cache hits and compilation times with `VERGO_LIBRARY_TRACE=1`.

Setup prepares common loop support and parts inferred from existing rules. New rules may need other parts. For a trusted CI cache, `vergo setup -yes -guide=false -all-libraries` prepares every variant. For timings, report `proof_library.compile_ns` separately from each rule's `lean_ns` in `vergo verify --json ./...`. Library builds can overlap proofs.

## Copy a working example

The Vergo repository keeps runnable examples in [`examples/`](https://github.com/nickethier/vergo/blob/main/examples/README.md). Copy the shape that matches the job.

- A Go rule: [`examples/rules/refund`](https://github.com/nickethier/vergo/blob/main/examples/rules/refund/README.md). From that folder, `vergo verify ./...` proves the fixed refund check. The README shows the wrapping version and the input that breaks it.
- A Quint model: [`examples/models/deadline`](https://github.com/nickethier/vergo/blob/main/examples/models/deadline/README.md). From that folder, `vergo verify` finds a missed poll. Copy the model, the test and `vergo.yaml`, then change them to the person's code.
- A service that talks over a network: the folders under [`examples/distributed`](https://github.com/nickethier/vergo/blob/main/examples/README.md#distributed-services).

Do not invent a new layout when one of these already runs.

`vergo setup` writes this skill. To get it for a newer Vergo, delete this folder and run `vergo setup -lean=false` again. That command also adds a short section to the end of `AGENTS.md` or `CLAUDE.md` if neither links to this skill, and creates an `AGENTS.md` if there is none. Tell the person if it changed one.
