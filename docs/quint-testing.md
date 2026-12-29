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
go get github.com/nickethier/vergo/pkg@VERSION
go mod tidy
vergo verify
```

If you built Vergo from a checkout, no published library matches it. The
printed command is then `go mod edit -replace`, which links your checkout.

The library, `github.com/nickethier/vergo/pkg`, is a Go module of its own. It
needs nothing but Go 1.25, so it adds no other requirement to your `go.mod`. Up
to v0.4.1 it was part of `github.com/nickethier/vergo`. If your `go.mod` still
requires that, replace it. The import paths stay the same.

```sh
go get github.com/nickethier/vergo@none github.com/nickethier/vergo/pkg@VERSION
go mod tidy
```

With both in `go.mod`, Go reports an `ambiguous import`. If a `tool` line in
`go.mod` runs the `vergo` command, use VERSION instead of `none`.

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

Two things about Quint cost beginners the most time.

- **Put each `nondet` inside the action that uses it**, as below, and not in
  `step`. An action then has only its own inputs, and two actions can use the
  same name. A `nondet` in `step` that picks from an empty set also stops every
  other action. `vergo connect` refuses a model that cannot take any step.
- Quint has many built-in names, and a model cannot use them for its own
  definitions. Common ones are `get`, `set`, `put`, `keys`, `item`, `next`,
  `size` and `head`.

```quint
action cancel = {
  nondet order = held.keys().oneOf()
  all {
    free' = free + held.get(order),
    held' = held.keys().exclude(Set(order)).mapBy(o => held.get(o)),
  }
}
action step = any { reserve, cancel }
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
- The generated test tries 500 runs with a fixed `Seed`, so they are the same
  every time. Remove the seed to try new ones. A failure still prints and saves
  its steps. If your code needs more than a few milliseconds for a run, lower
  `Traces` while you work.
- A tuple of the model is an `itf.Tuple` in `Snapshot`, also inside a set.
- `-omit` leaves out whole variables. If your code cannot show one field of a
  record, such as the time that a lease has left, make it a variable of its own.
- `vergo connect` does not change a test that exists. If you add an action to the
  model later, add its `mbt.Bind` and its line in `Require` by hand.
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
action reserve = {
  nondet order = ORDERS.oneOf()
  nondet n = 1.to(5).oneOf()
  all {
    n <= free,
    not(held.keys().contains(order)),
    free' = free - n,
    held' = held.put(order, n),
  }
}
```

No run then reserves too much, or the same order twice. Code that loses stock
in those cases still passes. Give the refusal an action of its own, with the
opposite condition and a state that stays the same, and add it to `step`.

```quint
action reserveRefused = {
  nondet order = ORDERS.oneOf()
  nondet n = 1.to(5).oneOf()
  all {
    or { n > free, held.keys().contains(order) },
    free' = free,
    held' = held,
  }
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

### Calls at the same time

A model in which every action is one call never tests two calls at once, and
`vergo verify` cannot tell you that. If your code promises something for that
case, such as one receiver for each message, add an action for it. Its handler
starts both calls in goroutines and waits for them, and the model says what the
two results may be together.

### What a pass says

A pass is a test result and not a proof. The result says how many sequences
ran, how many were different and how long the longest was. It warns if most of
them were repeats, if the model stopped before `MaxSteps`, or if an action never
ran.

### Code with goroutines and timers

Each generated run happens in a [`testing/synctest`](https://pkg.go.dev/testing/synctest)
bubble. Its clock moves only when every goroutine waits, so a sleep in your
code costs no real time. Vergo also lets all goroutines settle before it calls
`Snapshot`. That does not move the clock. If your code sets even a very short
timer in a step, sleep for a moment in the handler.

The race detector also watches the test. If a goroutine writes a field that
`Snapshot` or another handler reads, guard it with a `sync.Mutex`.

For code that talks over a network, give each server a transport that holds
every message until an action delivers or loses it. Then the model decides the
order. [Test code that sends messages](quint-messages.md) shows how, with a
ready-made network for the model and one for Go. The [raft example](../examples/distributed/raft/) does this for an
existing library, without changing it.

### Run a whole server in the test

If your server is written in Go, the test can often run all of it in the bubble,
with its files, timers and background loops. Minutes of its time then pass in a
few milliseconds, so one run can let leases expire and restart the server.

- Start the server in `Reset` without its listener, and call it through its Go
  API or a client that needs no network. Some projects have one for their own
  use, often called an embedded or in-process client. For gRPC and HTTP see
  [connections in memory](quint-messages.md#services-that-talk-http).
- Give it a new directory for each run, and turn off `fsync` if it has a setting
  for that.
- Stop everything in `Close`. A step that restarts the server stops it and starts
  it on the same directory.
- Wait in the handler for loops that look for work at intervals, for example with
  `time.Sleep(200 * time.Millisecond)`. That moves only the clock of the bubble.
  Choose timeouts in the model so that these short waits cannot decide the result.

**A channel in a package variable stops the clock.** It was made before the
bubble, so Go must assume that something outside could use it. `vergo verify`
then stops after a minute and says so. Make the channel where it is used. For a
channel that is never closed, `nil` does the same.

### Databases and other servers

A step ends when every goroutine in the bubble waits for another one, or for the
clock. A goroutine that waits for the network does not count, because something
outside the bubble could wake it. A server that `Reset` starts on a real address
therefore keeps the first step from ending. `vergo verify` stops after a minute
and names the goroutine.

Start the server once, before `mbt.Run`, and clear its data in `Reset`. Only the
client then runs in the bubble. This works with a real server and with one in the
test process, such as [miniredis](https://github.com/alicebob/miniredis).

```go
func TestOrdersMBT(t *testing.T) {
	server := miniredis.RunT(t) // outside the bubble
	mbt.Run(t, mbt.Config[ordersState]{
		NewDriver: func() mbt.Driver[ordersState] { return &ordersDriver{server: server} },
		// ...
	})
}
```

Close idle client connections in `Close`.

**The clock of the bubble stops at the Go code.** A server, or a database written
in C such as SQLite, has its own. An entry in a real Redis does not expire while
your test sleeps, and `strftime('now')` in SQL returns the real time.

- Pass times to the database from Go, if you can.
- Otherwise use a server whose clock the test can move. With miniredis, call
  `server.FastForward(d)` in the handler that sleeps for `d`.
- If neither works, leave what depends on that clock out of the model. The same
  steps can otherwise pass once and fail the next time.

### Keep the test in a module of its own

The test library needs Go 1.25. If your `go.mod` has an older version, `go get`
raises its `go` line to that, and a library passes this on to everyone who
imports it. Put the model and its test in a nested module to avoid that. Here the
library is `example.org/orders`.

```sh
mkdir modeltest && cd modeltest
go mod init example.org/orders/modeltest
go mod edit -replace example.org/orders=../
```

Write the model there and run `vergo connect` and `vergo verify` in that
directory. If a `go.work` file lists the modules of your repository, add the new
one with `go work use .`, or set `GOWORK=off`. The test can import the packages of
the library, also those in `internal`, but not use names that are not exported. An edit to the library
still makes the results stale.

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
the Go code, the test or the model make a result stale. `vergo verify` always runs
the checks again, also when nothing changed. Vergo keeps results and failures in
`.vergo/`. Add that directory to `.gitignore`.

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

A test that you wrote without `vergo connect` needs a `RegressionsDir` in its
`mbt.Config`, and the directory must exist.

Saved steps belong to one version of the model. After you change the model, let
it compute them again.

```sh
vergo regress update -target orders-go -test TestOrdersMBT
```

The actions and their inputs stay the same, and the states after them come from
the new model. Vergo keeps the result only if your code passes. If the model no
longer allows the steps, it changes nothing and says which file that is.
`vergo regress update` needs v0.5.0 or newer.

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

`vergo verify` tries a limited number of runs, so that it is quick. With a `Seed` in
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
