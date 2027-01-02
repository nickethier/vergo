# Vergo commands

Start with `scan`, which suggests a rule, and `try`, which looks for an input that breaks it. Neither needs more than Go. The standard proof path uses Lean. `vergo help` lists the everyday commands, `vergo help expert` lists the rest, and `vergo help COMMAND` explains one. To watch a check on a small program first, run the [refund example](../examples/rules/refund) or the [deadline example](../examples/models/deadline).

## Everyday commands

| Command | What it does | Read more |
| --- | --- | --- |
| `vergo scan ./...` | Suggest functions and Go rules to start with. `--all` lists every function | [Find a place to start](rules.md#find-a-place-to-start) |
| `vergo rules` | List the rules in your `_test.go` files | [Rules in Go](rules.md) |
| `vergo try` | Look for inputs that break them, without Lean. Also for code that Vergo cannot model | [Rules in Go](rules.md) |
| `vergo verify ./...` | Prove them for every input | [Rules in Go](rules.md) |
| `vergo setup` | Install Lean, build the proof library and write a skill for coding agents. `-quint` also installs Quint, for Apalache | [Setup](setup.md) |
| `vergo doctor` | Check your Go, Lean and module setup, and whether Quint and Java are there for Apalache. Exits 1 without Lean only with `-require-lean` | |
| `vergo version` | Show the installed version | |

## Scalar proofs

Use `vergo prove -policy native -run '^RuleInverse$' ./pkg` to check selected total scalar rules with the Go kernel. Paths are relative to the module root. The policy is required. The opt-in command does not change `verify` or its receipts.

From the module root, start `vergo prove -watch --json -policy native -cache .vergo/scalar ./pkg` for repeated editor checks. Send one line containing `check` after each save. Read one JSON response per line and inspect its status. EOF ends the session with the last request's status. Put `-watch` first. Watch excludes `-confirm-go` and `-receipt`. [Analysis reuse](design/logical-verification.md#n8-analysis-sessions) skips source lowering only on an unchanged selection. Every candidate is rechecked.

| Policy | Required checks |
|---|---|
| `native` | Go checks each proof certificate. |
| `lean` | Lean proves and audits each scalar goal. |
| `both` | The two engines check independently. |
| `replay` | Go checks each certificate and Lean reconstructs the exact derivation. Propositional certificates without Lean reconstruction cannot pass. |

All selected rules must lower and pass. There is no fallback to a weaker policy. Unsupported operations, missing evidence, timeouts and unconfirmed model witnesses fail the command. Only use `-confirm-go` with trusted code. It runs Go tests including package initialization and TestMain to confirm a failing unconditional root. Review the actual counterexample. Keep the source and installed tools stable during verification. Synchronous Go loading may return after the requested timeout.

Use `-cache DIR` for a private candidate cache. Every hit is checked again. Use `-receipt FILE` to create a new scalar receipt or `-compare FILE` to require an exact match after fresh verification. Store receipts and cache outside source inputs. Rebuilding the checker or changing the source graph, policy or Lean environment can invalidate comparison. A receipt is a record, not an authenticated statement. It cannot satisfy legacy status, coverage or modular contract requirements. See the [trust boundary](design/logical-verification.md#scalar-rollout-boundary).

## Rules written in Lean

Use these for a rule that Go cannot say. The [module guide](modules.md) walks through them.

| Command | What it does |
| --- | --- |
| `vergo init` | Create `vergo.yaml` |
| `vergo add ./pkg:Func --name ID` | Start a rule and a proof for a function |
| `vergo explain ID` | Show what has to be proved |
| `vergo verify [ID ...]` | Check the proofs |
| `vergo status [ID ...]` | Show whether earlier results are still current |

## Experimental modular contracts

Put `--contracts` immediately after `status`, `try` or `verify` and supply package patterns. Use [the contract guide](modular-contracts.md#using-the-pilot) for scope, authoring, replay and result interpretation. Only run `try` on trusted target code. These modes never produce production receipts.

## Expert commands

### Compare the compiled Go code with its Lean model

The [native conformance guide](native-conformance.md) covers these.

| Command | What it does |
| --- | --- |
| `vergo conform` | Run the Go code and the model on many inputs |
| `vergo replay FILE` | Rerun saved inputs |
| `vergo export` | Save a reviewed difference as a Go test |

### Test a Go service against a Quint model

Start with the [distributed systems overview](quint-messages.md). The [Quint testing guide](quint-testing.md) takes you through your first model, and the [reference](quint-reference.md) has the details. Vergo runs the models itself. Up to v0.5.0 it needs [Quint](setup.md#the-quint-install).

| Command | What it does |
| --- | --- |
| `vergo connect` | Write the Go test that [connects your own model](quint-testing.md#connect-your-own-model) to your code |
| `vergo model` | [Try or check a model](quint-testing.md#work-on-the-model-alone) on its own |
| `vergo model add` | List and copy [ready-made parts for a model](quint-messages.md#the-model), such as a network that loses messages |
| `vergo plan` | Show the settings `verify` would use |
| `vergo inspect` | Show the settings a test really uses |
| `vergo replay -target ID FILE` | Replay a trace against the Go code |
| `vergo hunt -target ID` | [Search longer](quint-testing.md#search-for-longer) for bugs that `verify` misses |
| `vergo shrink` | Find fewer steps that fail in the same way |
| `vergo regress` | Keep reviewed traces as regression tests, and update them after a change of the model |
| `vergo temporal` | Look into temporal properties |

### Work on one function without vergo.yaml

These print JSON or Lean source. The [examples](examples.md) show them in use, and `vergo help check` lists their options.

| Command | What it does |
| --- | --- |
| `vergo extract` | Write the intermediate form as JSON |
| `vergo emit` | Write the Lean model |
| `vergo validate` | Check the translation, without a rule |
| `vergo obligations` | Export [what has to be proved](contributor/obligations.md) |
| `vergo check` | Check a proof |
| `vergo witness` | Check that one input breaks a rule |
