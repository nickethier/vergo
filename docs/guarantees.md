# What a result means

Vergo reports several kinds of result. This page says what each one covers, what you still trust, and what stays outside the claim.

## Rule results

`vergo try` runs your real Go code. A failing input is a real failure of the rule on that input. A pass means the rule held for the inputs that were tried. It is not a proof.

`vergo verify` tries to prove a rule for every input that Vergo's model of Go admits.

| Result | Meaning |
| --- | --- |
| `proved` | Lean checked a proof that the rule holds for every modeled input. |
| `broken` | Vergo found an input that breaks the rule. |
| `unproved` | Vergo found neither a proof nor a failing input. |
| `blocked` | Vergo cannot model the code the rule calls. `vergo try` can still test the rule. |

A proof is about Vergo's model of the Go source. It is not a proof about the compiled binary, the operating system, or concurrent execution.

## Translation and model proofs

For a Lean contract, `vergo verify` reports two claims separately.

- `translation_validated` means the generated Lean model agrees with the extracted program on the checked interface. It does not prove the contract.
- `model_proved` means Lean checked the contract against that model, and the axiom audit accepted the proof.

A `model_proved` result covers the stated Lean proposition on the generated model. Translation agreement shares infrastructure with the generator. Other Go behavior, callers, package-wide correctness and compiler correctness stay outside that claim.

`vergo status` checks that recorded receipts still match the current sources. A matching receipt does not authenticate an earlier Lean run. CI should run a fresh `verify`.

## Model tests

A Quint model test runs your real code, including goroutines, for the runs that were tried. It is not a proof. It says nothing about events the model leaves out. `vergo verify` names actions that no run reached.

A temporal diagnostic applies only to the specified finite model and its fairness assumptions. It issues no receipt and establishes no Go liveness guarantee.

## Trusted assumptions

You still rely on:

- Vergo's translation from Go to the Lean model
- the reviewed rule, contract or model
- the assumptions that the report lists on `Assumes:` lines
- Lean, its standard library, and the pinned toolchain
- for model tests, Quint, the Go test adapter, and the simulated clock and network

The axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`. Lean sources can execute code. Review them as you would review a program.

Some library calls are assumed to match Go's documentation rather than translated. Current examples include `strings.Compare`, some string searches, `slices.Insert`, `slices.Compact`, and selected `time` and assembly paths. The report names each assumption. [Proofs about Go's own library](../stdlib/README.md) records which of those assumptions have a separate proof of the Go source.

For [`strconv.ParseFloat(s, 64)`](modules.md#parse-a-number), the proof covers the caller's handling of independent results. The named `parse_float64` assumption allows every float64 on success and positive zero or either infinity on failure. Only error nilness is modeled. Syntax, exact conversion and agreement between repeated calls are outside the guarantee.

## Dates and time zones

Vergo can model calendar operations and named time zones. A proof about a zone assumes that the zone gives the same answer for the same moment, without a panic. Published notes for older releases describe the limits of those releases. This page describes current behavior.

## Limits

Concurrency, databases, package initialization with side effects, reflection, unsafe memory, and the compiled binary are outside a rule proof. [Go language coverage](language-coverage.md) is the generated list of supported Go shapes. [Current limits](rules.md#current-limits) names the rule cases Vergo still refuses.

Neither a proof nor a model test can tell you that the rule or the model is what you wanted. Review them as carefully as code.

## Opt-in scalar results

Use `vergo prove` for total scalar rules. Native trusts the Go translation and derivation checker. Lean trusts the translation, Lean kernel and configured audit. Both requires both paths on the same claims. Replay checks the exact native derivation in Lean and fails for unsupported proof versions. All modes depend on stable source files and trusted tools. A model witness becomes a source refutation only after explicit successful Go confirmation. Run that option only in a trusted module.

Keep running your usual verification gate. Compare the [experimental scalar results](design/logical-verification.md#scalar-rollout-boundary) separately. An old scalar receipt cannot satisfy a new run or replace a verification receipt. Rebuild it after any checker, input, policy or target change.
