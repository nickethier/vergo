# Test a Go service against a Quint model

Use a Quint model to choose inputs and predict the state after each input.
A Go test adapts those inputs to the service. Vergo compares the observed
state at initialization and after every step. It can also check the model
independently, or validate a history produced by the service.

## Start in a fresh module

You need Go 1.26 or newer and nothing else. Install Vergo and Quint.

```sh
go install github.com/nickethier/vergo/cmd/vergo@latest
vergo setup -quint -lean=false -guide=false
```

[`vergo setup -quint`](setup.md#the-quint-install) shows what it downloads and
asks first. It uses a Quint 0.35 that you already have. The `-quint` option
and `vergo connect` need Vergo v0.3.0 or newer. Then create the starter.

```sh
mkdir deadline && cd deadline
go mod init example.org/deadline
vergo init-quint
```

It prints the commands to run next, with the library version that matches your
`vergo` command in place of VERSION. The verification fails on purpose, on the
second busy poll.

```sh
go get github.com/nickethier/vergo@VERSION
go mod tidy
vergo verify
```

If you built Vergo from a checkout, no published library matches it. The
printed command is then `go mod edit -replace`, which links your checkout.

The result shows every step of the run that failed, and what each step changed
in the model. Below them are the two values that differ.

```text
✗ deadline-go: the code and the model disagree
  13 of 20 sequences of steps failed. This is the first:

       start              pending = false, polls = 0
    1  submit()           pending = true
    2  poll(busy: true)   polls = 1
    3  poll(busy: false)  pending = false, polls = 2
    4  submit()           pending = true, polls = 0
    5  poll(busy: true)   polls = 1
    6  poll(busy: true)   pending = false, polls = 2   <-- they differ here

  After step 6:
    pending   model false   code true
```

Follow the generated
[walkthrough](../cmd/vergo/init_quint/README.md#inspect-the-expected-failure)
to replay the failing ITF, fix the Go boundary condition, promote the
case and recheck both targets. The starter counts scheduling steps in polls.
It makes no promise about elapsed time or eventual scheduling.
`init-quint` refuses an existing `vergo.yaml` or `quintstarter/`. It does not
change `go.mod`.

## Connect your own model

Write the model first. Give every step a named action, and add a `val` that
must be true in every state, such as `val safe = balance >= 0`. Then let Vergo
write the Go side. Run this at the module root.

```sh
vergo connect -spec orders/verify/orders.qnt -invariant safe
```

The command reads the model and creates `orders/orders_mbt_test.go`. The file
has a struct with the model's variables, one function for each action with its
inputs already typed, and a test that runs them. It also adds two checks to
`vergo.yaml`. One samples the model by itself and one runs the Go test. Nothing
existing is overwritten.

Before it writes anything, the command tries 1,000 random runs of the model. If
one of them breaks the invariant, it shows the steps and stops, because a test
against that model could not work.

Fill in each `TODO`:

1. Start your service in `Reset`, in the same state as the model's `init`.
2. Call your code from each action.
3. Read the state back from your code in `Snapshot`. Use `itf.SetOf` where the
   order does not matter.

Then run `vergo verify`. If a run fails, it shows all steps that led there, and
saves them so that you can [keep them as a test](#keep-a-failure-as-a-test).
A run can fail in several ways. The code can end up in another state, return an
error for a step that the model allows, panic, or leave a goroutine running. If
the model breaks its own invariant, Vergo shows those steps instead and does not
test the code.

- A model often has variables that your code has nothing like, such as a history
  of all requests. Leave them out with `-omit history`. The test then compares
  the others.
- The generated test requires every action to run at least once. If one never
  does, raise `MaxSteps` or check the condition that guards it. A test without
  such a requirement still passes, but `vergo verify` lists each action as
  "never tested". Only actions bound with `mbt.Bind` can be listed.
- The generated test sets `Seed`, so every run tries the same sequences. Remove
  it to try new ones each time. A failure still prints and saves its steps.
- The Go check uses the race detector, which needs a C compiler on Linux. Add
  `race: false` to the Go target if your code runs no goroutines.
- For a module with constants, name the instance with `-module`. Your test can
  use short names such as `free` for `pool2::pool::free`, unless two variables
  end in the same name.
- `vergo connect` refuses a model if a step has no action name, or if one
  action name comes with different inputs, because a Go handler could not tell
  those steps apart.

### Requests that your code must refuse

A test tries only the steps that the model allows. Suppose the model reserves
stock on two conditions.

```quint
action reserve(order, n) = all {
  n <= free,
  not(held.keys().contains(order)),
  free' = free - n,
  held' = held.put(order, n),
}
```

No run then reserves too much, or the same order twice. Code that loses stock
in those cases still passes. Give the refusal an action of its own, with the
opposite condition and a state that stays the same. Add it to `step` with the
same `nondet` picks as `reserve`.

```quint
action reserveRefused(order, n) = all {
  or { n > free, held.keys().contains(order) },
  free' = free,
  held' = held,
}
```

Its handler calls the same code, and fails if the code accepts the request.

```go
if d.stock.Reserve(in.Order, in.N) == nil {
	return errors.New("Reserve accepted a request that it should refuse")
}
return nil
```

`vergo connect` names the actions of your model that have a condition.

### What a pass says

A pass is a test result and not a proof. The result says how many sequences
ran, how many were different and how long the longest was. It warns if most of
them were repeats, if the model stopped before `MaxSteps`, or if an action never
ran.

### Code with goroutines and timers

Each generated run happens in a [`testing/synctest`](https://pkg.go.dev/testing/synctest)
bubble. Its clock moves only when every goroutine waits, so a sleep in your
code costs no real time. Vergo also lets all goroutines settle before it calls
`Snapshot`.

For code that talks over a network, give each server a transport that holds
every message until an action delivers or loses it. Then the model decides the
order. [Test code that sends messages](quint-messages.md) shows how, with a
ready-made network for the model and one for Go. The [raft example](../examples/distributed/raft/) does this for an
existing library, without changing it.

## Read a verification result

`vergo verify` prints one block for each check. The check of the model comes
first. If it fails, the model itself is wrong, and the Go check cannot tell you
much.

When the code and the model disagree, the block lists every step of the first
sequence that failed. The first column is the action with its inputs. The second
is what the step changed in the model. If an input is long, the second column
only names it. If the sequence has more than 15 steps, the first line already
says what differs.

`vergo explain ID` shows the same result again, with the settings of the check.
`vergo status` says whether results still belong to the current code. Edits to
the Go code, the test or the model make a result stale, and `vergo verify` then
runs the check again.

## Keep a failure as a test

When a run of your code fails, the block ends with commands to copy. The first
runs the same steps again.

```sh
vergo replay -target orders-go -test TestOrdersMBT .vergo/failures/mbt-EXAMPLE.itf.json
```

Fix the code, and use it to see that the steps now pass. If the model was wrong
instead, fix the model and run `vergo verify`, because saved steps belong to the
model that they came from.

The last command keeps the steps. It works once they pass, and copies them to
the `RegressionsDir` of the test, which is `testdata/orders` here. Commit the
new file. The test runs these steps first from then on, also where Quint is not
installed.

```sh
vergo regress add -target orders-go -test TestOrdersMBT -expect itf .vergo/failures/mbt-EXAMPLE.itf.json
```

A test that you wrote before `vergo connect` created this directory needs a
`RegressionsDir` in its `mbt.Config`.

### Find a shorter run

Random runs often take many steps that have nothing to do with the bug. After
more than eight steps, `vergo verify` prints a command that looks for fewer.

```sh
vergo shrink -target orders-go -test TestOrdersMBT .vergo/failures/mbt-EXAMPLE.itf.json
```

It leaves steps out as long as the code still fails in the same way, and saves
the result as a new file. That takes ten seconds to a minute. In the
[payment example](../examples/distributed/payment/), a server that charges a
repeated order twice failed after 10 steps, and 5 of them are enough. The
[reference](quint-reference.md#shrinking-and-model-counterexamples) says what
counts as the same failure. Keep the shorter file as the test.

## Search for longer

`vergo verify` tries a small number of runs, so that it is quick. With a `Seed` in
the test they are the same ones each time. A bug that needs an unusual order of events can stay
hidden. `vergo hunt` tries new random runs for as long as you like.

```sh
vergo hunt -target orders-go -time 30m
```

It stops at the first run that fails, saves it, and looks for fewer steps that
fail in the same way. The output then has the same steps and commands as above.
Many of its runs are two or four times as long as those of the test. It also
finds code that never finishes, and a panic that ends the whole test.

Use it after a larger change, or overnight. If no run fails, that is still not a
proof, and `vergo verify` does not count it. The
[reference](quint-reference.md#hunt-for-rare-failures) lists the settings.

## Work on the model alone

You need no Go code and no `vergo.yaml` to try a model.

```sh
vergo model sim -spec orders/verify/orders.qnt -invariant safe
vergo model verify -spec orders/verify/orders.qnt -invariant safe -max-steps 5
```

The first tries random runs. The second tries every run of up to five steps. It
needs Java 21, and it gets slow quickly as the number of steps grows. Both show
the steps to a state that breaks the invariant.

To run the second kind in `vergo verify` as well, set `mode: both` and
`bmc_max_steps: 5` on the model's target in `vergo.yaml`.

## Learn more

- The [reference](quint-reference.md) covers every setting, the JSON results,
  a model and test written by hand, and checks that a model really reaches a
  state.
- [Test code that sends messages](quint-messages.md) is the next guide. It is
  about messages that get lost or arrive twice.
- [Test distributed services](distributed.md) lists the examples and the tools
  for networks, clocks and recorded histories.
- The [raft example](../examples/distributed/raft/) tests an existing library.
