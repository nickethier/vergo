# ![Vergo — Go beyond tests.](docs/assets/vergo.jpg)

**Your tests try some inputs. Vergo tries to prove your rule for all of them. A proof is strong evidence, so keep your tests too.** Write a rule about your code as an ordinary Go function. Vergo looks for an input that breaks it, then tries to prove that there is none.

**Some bugs need events in the wrong order**, such as a late timer, a lost message or a crash. For those, describe how your service should behave in a short [Quint](https://quint-lang.org) model. Vergo plays random runs of the model against your real Go code and shows the steps where the two disagree.

[Website](https://nickethier.github.io/vergo/) · [Rules](#check-one-function-with-a-rule) · [Models](#test-the-order-of-events-with-a-model) · [Which one?](#rule-or-model) · [Coding agents](#work-with-coding-agents) · [Run in CI](#run-in-ci) · [What a pass means](#what-a-pass-means) · [Documentation](#documentation)

## Install

You need Go 1.26 or newer, and nothing else to start.

```sh
go install github.com/nickethier/vergo/cmd/vergo@latest
```

| To do this | You also need | Install it with |
| --- | --- | --- |
| Find inputs that break a rule | Nothing | |
| Prove a rule | Lean | `vergo setup` |
| Test code against a model | A C compiler on Linux. Up to v0.5.0 also Quint | `vergo setup -quint -lean=false -guide=false`, up to v0.5.0 only |

[`vergo setup`](docs/setup.md) downloads the right version for Vergo's own use. It supports Linux and macOS, shows you the plan and asks first.

## Check one function with a rule

Clone this repository and run the refund example.

```sh
git clone https://github.com/nickethier/vergo
cd vergo/examples/rules/refund
vergo verify ./...
```

The first version of the function, whose tests pass, is:

```go
func CanRefund(paid, refunded, amount uint64) bool {
    return refunded+amount <= paid
}
```

The folder checks one rule: a refund never exceeds what is left of the payment.

```go
func RuleCanRefund(paid, refunded, amount uint64) bool {
    if refunded > paid {
        return true // not a state we allow
    }
    return !CanRefund(paid, refunded, amount) || amount <= paid-refunded
}
```

Put that wrapping return back and run `vergo try`. Vergo finds an input that breaks the rule.

```text
RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)
```

`refunded+amount` is too big for a `uint64` and wraps around to 0, so the function allows an enormous refund. The files in the folder already use the fix, which compares without adding: `refunded <= paid && amount <= paid-refunded`. With Lean installed, `vergo verify ./...` proves that the fixed function follows the rule for every combination of the three inputs. The [example README](examples/rules/refund/README.md) has the same steps.

### Write your first rule

The first three steps need only Go.

1. **Get a rule.** Run `vergo scan` in your module. It [picks a few functions and writes a first rule for each](docs/rules.md#find-a-place-to-start). To choose for yourself, take a small decision where a mistake would be expensive: a limit, a permission, a price, a state change.
2. **Say what you mean.** Put the rule in a `_test.go` file and change it until it says what must be true. A rule is a function named `RuleXxx` that returns `true` whenever the rule holds. It imports nothing from Vergo, so your `go.mod` stays as it is.
3. **Try to break it.** Run `vergo try`. It calls the rule with thousands of inputs and shows the simplest one that fails. Fix the code or the rule. Add `-save` to keep the input as an ordinary Go test.
4. **Prove it, if you want more.** Run `vergo setup` once to install Lean, then `vergo verify ./...`. It tries to prove your rules for every input. You write no Lean.

After `vergo verify`, each rule is `proved`, `broken` with a failing input, `unproved` if Vergo found neither, or `blocked` if Vergo cannot model the code it calls. Vergo models [a subset of Go](docs/language-coverage.md), so expect blocked rules in real projects. They are still worth having: `vergo try` runs your real code and can often test them. `vergo rules` lists your rules and says which ones Vergo can model.

The [guide to Go rules](docs/rules.md) covers these commands and how to avoid a rule that says too little.

## Test the order of events with a model

This code keeps a seat for a customer for ten minutes while they pay. Its tests pass.

```go
// Hold keeps the seat for a customer for ten minutes.
func (s *Seat) Hold(customer string) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.holder != "" || s.owner != "" {
		return false
	}
	s.holder = customer
	time.AfterFunc(10*time.Minute, s.Release)
	return true
}
```

A model says what should happen, without saying how the code does it. It has one action for each thing that can happen, and time is one of them.

```quint
// Five minutes pass. A hold ends after ten.
action wait = all {
  minutes' = if (minutes > 5) minutes - 5 else 0,
  holder' = if (minutes > 5) holder else "",
  owner' = owner,
  paying' = paying,
}
```

Vergo runs the model's steps against the code and compares the two after each one.

```console
$ vergo verify
…
✗ seat-go: the code and the model disagree
  7 of 50 sequences of steps failed. This is the first:
…
    1  wait()            (no change)
    2  wait()            (no change)
    3  hold(who: "ann")  holder = "ann", minutes = 10, paying gains "ann"
    4  wait()            minutes = 5
    5  release()         holder = "", minutes = 0
    6  hold(who: "ann")  holder = "ann", minutes = 10
    7  wait()            minutes = 5   <-- they differ here
…
  After step 7:
    holder   model "ann"   code ""
```

Ann gave the seat back and took it again, but the timer from the first hold kept running. Five minutes into the second hold, it takes the seat away. The waiting costs no real time, because the test has its own clock, which moves on when all of your code is waiting.

### Write your first model

The [models guide](https://nickethier.github.io/vergo/models.html) builds this example from the start and needs no experience with Quint. To watch a check find a bug, clone this repository and run:

```sh
git clone https://github.com/nickethier/vergo
cd vergo/examples/models/deadline
vergo verify
```

The check fails on the second busy poll. The [example README](examples/models/deadline/README.md) shows how to replay the failure, fix the Go code and keep the failing steps as a test.

For your own code, write a model with a named action for each step and let `vergo connect` write the Go test. You fill in how to start your code, what each action calls and how to read the state back. The test imports a Vergo package, so this adds Vergo to your `go.mod`. You can [keep it in a module of its own](docs/quint-testing.md#keep-the-test-in-a-module-of-its-own).

| Command | What it does |
| --- | --- |
| `vergo connect` | Writes the Go test that [connects your model](docs/quint-testing.md#connect-your-own-model) to your code. |
| `vergo verify` | Checks the model, then tests your code against it. |
| `vergo hunt` | [Searches longer](docs/quint-testing.md#search-for-longer) for rare failures. |
| `vergo shrink` | Finds fewer steps that fail in the same way. |
| `vergo regress add` | [Keeps a failure](docs/quint-testing.md#keep-a-failure-as-a-test) as a test that runs first from then on. |

This also works for services that talk over a network. Vergo has a [simulated network and clocks](docs/quint-messages.md), so a model can lose, repeat and delay messages, or restart a server. These examples are ready to run.

- [hashicorp/raft](examples/distributed/raft): three real servers of an existing library, unchanged, through elections, lost messages and restarts.
- [Payments over HTTP](examples/distributed/payment) and [a gRPC service](examples/distributed/grpc), with connections that break.
- [A durable outbox](examples/distributed/outbox) and [a lease with an expired writer](examples/distributed/fenced), with crashes and slow clocks.

[Test distributed services](docs/quint-messages.md) has the rest.

## Rule or model?

| | Rule | Model |
| --- | --- | --- |
| **The question** | Is this true for every input? | Does my code do the right thing in any order of events? |
| **Typical bugs** | Overflow, a wrong limit, a missed case | A late timer, a repeated message, a restart at a bad moment |
| **You write** | A short Go function that returns a `bool` | A model in Quint, and a Go test that connects it |
| **A pass means** | Proved for every input, according to Vergo's model of Go | Code and model agreed in every run that was tried |
| **A failure shows** | An input that breaks the rule | The steps that led to the first difference |

Many services need both: prove the decision, and test the story around it. [Rules, models or both](https://nickethier.github.io/vergo/choose.html) has examples. Keep ordinary tests for the cases you know and for what neither covers.

## Work with coding agents

`vergo setup` also adds a [skill for coding agents](docs/setup.md#the-skill-for-coding-agents) to your module. It covers rules and models. A rule is short enough to review, and it holds the code to what you meant. The skill tells agents never to weaken a rule or a model that you have accepted to make a check pass. The [examples](examples/README.md) are patterns an agent can copy.

To try Vergo on your own code, give your agent this prompt:

```text
Read the Vergo skill if it is in this module. Pick one function where a mistake would be expensive, such as a limit, a permission, a price or a state change. Write a RuleXxx function in a _test.go file that says what must be true. Run vergo try. If it finds a failing input, show me the input and say whether the code or the rule is wrong. Do not weaken the rule to make the check pass. If Lean is installed, run vergo verify ./... and report proved, broken, unproved or blocked for each rule.
```

## Run in CI

On GitHub, the [Vergo action](docs/github-action.md) checks the rules on every pull request. It says which rules hold, which broke and with what input, which are not proved yet, and which rules the pull request itself changed. With `quint: true` it also [tests your code against your models](docs/github-action.md#test-against-quint-models).

```yaml
      - uses: nickethier/vergo@v0.5.0
        with:
          quint: true # only if you have models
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

`setup` installs Lean in `~/.vergo`, which you can cache between runs. The first `verify` proves your Go rules and exits 1 unless every rule is proved. The second checks the targets in `vergo.yaml`, which include your models. Keep only the one you use. Up to v0.5.0, add `-quint` to `setup` for models.

Commit your rules, and `vergo.yaml`, contracts, proofs and helpers if you have them. Ignore `.vergo/`. Keep the exit status and archive the report. Check that the expected targets and platforms are present. Removing a target from the manifest can leave the remaining checks green. Locally, `vergo status` reports whether previous results are current. CI should always run a fresh `verify`.

## What a pass means

**A proof** covers every input, for Vergo's model of your code. Vergo translates the Go function and the code it calls into a program that Lean can run, and Lean checks the proof about that program. You still rely on Vergo's translation, and on the assumptions that the report lists. Concurrency, databases and the compiled binary are outside it. [What Lean checks](docs/architecture.md#what-lean-checks) has the details.

**A model test** runs your real code, goroutines included, but only for the runs that were tried. It is not a proof. It says nothing about events that the model leaves out, and `vergo verify` names the actions that no run reached.

Both compare your code with what you wrote down. Neither can tell you that the rule or the model is what you wanted, so review them as carefully as code.

## Contracts in Lean

Some properties do not fit in a Go rule, such as one about every sequence of calls. For these you write a contract in Lean, and you or a coding agent write the proof. The [module guide](docs/modules.md) takes you through it, and the [examples](docs/examples.md#what-contracts-can-say) range from quotas to sorting and bbolt's page headers. To see one pass, run `(cd testdata/module && vergo verify)` in a checkout of this repository.

## Documentation

- **Rules:** [Go rules](docs/rules.md) · [Go language coverage](docs/language-coverage.md) · [Standard library coverage](stdlib/README.md)
- **Models:** [Quint testing](docs/quint-testing.md) · [Code that sends messages](docs/quint-messages.md) · [Distributed services](docs/quint-messages.md) · [Reference](docs/quint-reference.md)
- **Contracts in Lean:** [Module guide](docs/modules.md) · [Examples](docs/examples.md) · [Compare Go with its Lean model](docs/native-conformance.md)
- **Examples:** [Runnable examples](examples/README.md)
- **Project:** [Commands](docs/commands.md) · [Setup](docs/setup.md) · [Architecture](docs/architecture.md) · [Roadmap](docs/roadmap.md) · [Releases](https://github.com/nickethier/vergo/releases) · [Research findings](docs/history/research/findings.md)

Vergo is open source under the [MIT license](LICENSE). The Scholar pays homage to the Go gopher designed by Renée French.
