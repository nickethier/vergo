# ![Vergo — Go beyond tests.](docs/assets/vergo.jpg)

**Your tests try some inputs. Vergo tries to prove your rule for all of them. A proof is strong evidence, so keep your tests too.** Write a rule about your code as an ordinary Go function. Vergo looks for an input that breaks it, then tries to prove that there is none.

[Website](https://nickethier.github.io/vergo/) · [Try it](#try-it) · [Useful without Lean](#useful-without-lean) · [Write your first rule](#write-your-first-rule) · [Where Vergo fits](#where-vergo-fits) · [Properties beyond Go rules](#adopt-in-a-go-module) · [Run in CI](#run-in-ci) · [What a pass means](#what-a-pass-means)

## Try it

You need Go 1.26 or newer, and nothing else to start.

```sh
go install github.com/nickethier/vergo/cmd/vergo@latest
vergo demo
```

The demo takes this function, whose tests pass.

```go
func CanRefund(paid, refunded, amount uint64) bool {
    return refunded+amount <= paid
}
```

It checks one rule: a refund never exceeds what is left of the payment.

```go
func RuleCanRefund(paid, refunded, amount uint64) bool {
    if refunded > paid {
        return true // not a state we allow
    }
    return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
```

Vergo finds an input that breaks it.

```text
RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)
```

`refunded+amount` is too big for a `uint64` and wraps around to 0, so the function allows an enormous refund. The fix is to compare without adding: `refunded <= paid && amount <= paid-refunded`. With Lean 4.22.0, which [`vergo setup`](docs/setup.md) installs for you, the demo then proves that the fixed function follows the rule for every combination of the three inputs.

## Useful without Lean

Lean is only for proofs. These work with Go alone, or with Quint for models, and find real bugs before you decide whether you want proofs.

- **`vergo scan`** suggests functions that are worth a rule and writes a first rule for each. It reads your code and does not run it.
- **`vergo try`** calls your rules with thousands of inputs and shows the simplest one that breaks a rule. Rules are ordinary Go functions that import nothing from Vergo, so your `go.mod` stays as it is.
- **[Quint models](docs/distributed.md)** find bugs that depend on the order of events, such as a late timer or a crash. The test imports a Vergo package, so this adds Vergo to your `go.mod`.

These are tests: they can find a bug and cannot rule one out.

## Write your first rule

To prove rules, and to let coding agents work with them, run this once in your module.

```sh
vergo setup
```

`vergo setup` needs Vergo v0.2.0 or newer. `vergo version` shows yours.

It installs the version of Lean that Vergo needs (a 394 MB download on Linux) and writes a [skill for coding agents](docs/setup.md#the-skill-for-coding-agents). It shows you the plan and asks first. You can skip it for now, because `vergo rules` and `vergo try` need only Go.

Start with a small decision where a mistake would be expensive: a limit, a permission, a price, a state change. `vergo scan` picks a few functions in your module and writes a first rule for each. Put the rule in a `_test.go` file, name it `RuleXxx`, and return `true` whenever the rule holds.

| Command | What it does | Needs Lean |
| --- | --- | --- |
| `vergo scan` | [Suggests functions and rules](docs/rules.md#find-a-place-to-start) to start with. | No |
| `vergo rules` | Lists your rules, and says which ones Vergo can model. | No |
| `vergo try` | Looks for inputs that break them. Add `-save` to keep a failure as a Go test. | No |
| `vergo verify ./...` | Tries to prove them for every input. You write no Lean. | Yes |

Each rule ends up `proved`, `broken` with a failing input, `unproved` if Vergo found neither, or `blocked` if Vergo cannot model the code it calls. `vergo try` still tests the last two. The [guide to Go rules](docs/rules.md) covers these commands and how to avoid a rule that says too little.

## Where Vergo fits

Vergo fits best where the rule is easy to state independently of the code. Keep tests and fuzzing for callers, integration behavior and cases you haven't thought to specify.

These examples use contracts and proofs written in Lean.

| Engineering question | Example | What the proof covers |
| --- | --- | --- |
| Can a rejected request change quota? | [Quota.Take](testdata/module) | Rejection preserves state. Success deducts exactly the request. |
| Can a sequence of operations lose capacity? | [Reservation state machine](examples/reservation) | Across every finite sequence of reserve, commit, release and cancel, the three buckets still sum to the original capacity. |
| What happens with duplicate keys? | [Binary search](docs/ordered.md) | For sorted `uint64` inputs, search returns the earliest insertion point and reports membership correctly. |
| Can a sort silently drop a duplicate? | [Slice sorting](docs/mutation.md#sorting-replay) | Under the documented size bound, the result is sorted and preserves the count of each value. |
| Can a mixed flag pass as a valid page? | [bbolt page headers](docs/milestones/milestone-7-results.md) | For a stable, non-nil page, the classifier accepts exactly four values. It rejects combinations like `0x03`. |
| Can an increment corrupt another field? | [bbolt header updates](docs/milestones/milestone-8-results.md) | The sequence wraps at 64 bits and the bucket root stays unchanged under exclusive access to a non-nil receiver. |
| Can replacing the root change the freelist decision? | [bbolt metadata](docs/milestones/milestone-9-results.md) | Root replacement preserves the freelist ID. Only the all-ones ID makes the metadata predicate return false. |
| Can the verifier report success on an incomplete run? | [Vergo’s own checks](docs/examples.md#check-vergo-itself) | The acceptance decision requires a positive check count, matching totals and zero failures. The counting logic has separate tests. |

Vergo supports a subset of Go. Value methods, direct helper calls and small records are good starting points. Vergo also supports [read-only pointer methods](docs/modules.md#read-only-pointer-methods) on [nested value records](docs/milestones/milestone-31.md) with a stable, non-nil receiver. Direct scalar helpers can [compose with typed loops, conditional maps and pointer snapshots](docs/milestones/milestone-24.md). [Interface dispatch](docs/milestones/milestone-21.md) is limited to closed sets of supported types. Selected loops and slice algorithms have [specialized profiles](docs/examples.md#choose-a-profile).

## Adopt in a Go module

Go rules need nothing from this section. It is for properties that a Go rule cannot express or that Vergo does not prove by itself, such as a rule about every sequence of calls. You write the contract in Lean, and you or a coding agent write the proof.

Your module needs no Vergo dependency. To replay a complete example first, run `(cd testdata/module && vergo verify)` from a Vergo checkout.

### 1. Find a candidate

In your own module, run the following. Replace `.:Quota.Take` with a function from `vergo scan --all`.

```sh
vergo doctor
vergo scan --all ./...
vergo explain .:Quota.Take
```

`scan` works without Lean. With `--all` it lists every function Vergo can model for this build and reports the first blocker for unsupported code. Without it, `scan` [suggests a few Go rules](docs/rules.md#find-a-place-to-start) to begin with. Use `explain` to review how inputs and results are represented before deciding what to prove.

### 2. Agree on the rule

For a module with no manifest yet, initialize it and register the target.

```sh
vergo init
vergo add .:Quota.Take --name take
vergo verify take
```

**Expect the first check to fail.** The scaffold gives you two files to complete. Writing a new proof requires Lean. Running an existing proof only requires the toolchain.

- In `verify/take/Contract.lean`, define the behavior reviewers expect. For example, should a request for exactly the remaining quota succeed? The [example contract](testdata/module/verify/Take.lean) says yes.
- In `verify/take/Proof.lean`, show why the generated model meets that contract. A teammate or coding agent can work on the [proof](testdata/module/verify/TakeProof.lean) while reviewers keep the contract fixed.

To compare the compiled Go method with the generated Lean model on concrete inputs, run `vergo conform -target take`. The [native conformance guide](docs/native-conformance.md) also covers independent specifications, bounded domains, stateful traces, replay and [exporting reviewed failures as Go tests](docs/native-conformance.md#export-a-reviewed-counterexample).

Rerun `vergo verify take`. If it fails, the output shows where the proof stopped and what Lean still needs. Agents can use `vergo verify take --json` for the same facts. A failed proof does not show that the code is wrong. A warning that the rule is always true means the pass says nothing about your code. The [module guide](docs/modules.md) walks through both files. For more complex proofs, [inspect the steps that need justification](docs/obligations.md) alongside their Go source locations.

### 3. Review changes against the same contract

For a refactor, rerun the existing proof first. If the proof depends on the old implementation, update it against the same rule. If the intended behavior changes, review the contract change explicitly.

In the [quota experiment](docs/milestones/milestone-5-results.md), changing `<` to `<=` broke both the method and machine proofs. Reversing the operands and the comparison together preserved both proofs.

## Run in CI

On GitHub, the [Vergo action](docs/github-action.md) checks the rules on every pull request. It says which rules hold, which broke and with what input, which are not proved yet, and which rules the pull request itself changed.

```yaml
      - uses: nickethier/vergo@v0.4.1
```

The [guide](docs/github-action.md) has the whole workflow. It needs no secrets and only read access, so it is safe on pull requests from forks.

On another CI service, or to check the targets in `vergo.yaml`, run the commands yourself in a clean job. Checking rules runs your code, and Lean files can execute code too, so keep secrets and write credentials away from contributions you do not trust.

```sh
set -e
vergo setup -yes -guide=false
vergo doctor
vergo verify ./...
vergo verify --json --full > vergo-report.json
```

`setup` installs Lean in `~/.vergo`, which you can cache between runs. The first `verify` proves your Go rules and exits 1 unless every rule is proved. The second checks the targets in `vergo.yaml`. Keep only the one you use.

Commit your rules, and `vergo.yaml`, contracts, proofs and helpers if you have them. Ignore `.vergo/`. Keep the exit status and archive the report. Check that the expected targets and platforms are present. Removing a target from the manifest can leave the remaining checks green. Locally, `vergo status` reports whether previous results are current. CI should always run a fresh `verify`.

## Test distributed services

Vergo can also drive tests of a Go service from a [Quint](https://quint-lang.org) model, with message loss, crashes and clock changes. It answers a different question and needs more tools, so it has [its own page](docs/distributed.md).

## What a pass means

Vergo reads the selected Go function and its supported dependencies, translates them into a program Lean can run, and checks two things.

1. **Translation agreement.** The generated model agrees with Vergo’s interpreter for the translated program. Where supported, `validate` checks this alone. Even the [loop that skips an addition](docs/examples.md#verify-a-loop) passes this step.
2. **Behavior.** `check` also asks Lean to verify the proof against the selected contract. `verify` runs the configured checks across your module’s target and platform matrix.

The guarantee applies to the model under the contract’s assumptions. You still rely on Vergo’s Go extraction, translation and interpretation of Go behavior. A proof about a reservation method leaves concurrency, persistence, callers and the compiled binary outside its scope.

[Trust boundary](docs/consolidation.md#what-lean-checks) · [Commands](docs/commands.md) · [CLI examples](docs/examples.md) · [Go language coverage](docs/language-coverage.md) · [Standard library coverage](docs/roadmap.md) · [Research findings](research/findings.md)

The Scholar pays homage to the Go gopher designed by Renée French.
