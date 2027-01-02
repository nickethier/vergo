# Test a service against a Quint model

For a protocol, a queue or a service that must survive crashes and lost messages, a rule about one function is not enough. A [Quint](https://quint-lang.org) model in a `.qnt` file says which steps can happen and what must stay true. Vergo runs the same steps against the Go code and compares the state after each one.

## Who owns what

**The person owns the model**: its steps, its invariant and the variables that the test compares. Without their approval, do not weaken them, leave a variable out, or remove a coverage requirement to make a check pass. You can draft a model. Explain its steps and its invariant in plain words, and ask whether they are right.

**You own the Go test** that connects the model to the code, and the code itself.

## Copy a working example

[`examples/models/deadline`](https://github.com/nickethier/vergo/blob/main/examples/models/deadline/README.md) is a complete model, test and `vergo.yaml`. Run `vergo verify` in that folder to see the check fail, then follow its README to fix the code. Copy that layout for a new service. For messages, clocks and crashes, copy from [`examples/distributed`](https://github.com/nickethier/vergo/blob/main/examples/README.md#distributed-services).

## Connect a model to the code

1. Vergo runs Quint models itself. Only v0.5.0 and older need Quint (`vergo version` shows yours): `vergo setup -quint` installs it. It is a download of up to 140 MB, so ask the person first.
2. Give every step of the model a named action, and the invariant a `val`. Put each `nondet` inside the action that uses it, not in `step`. Do not name anything like a Quint built-in, such as `get`, `set`, `put`, `keys`, `item` or `next`.
3. Run `vergo connect -spec FILE -invariant NAME`. It writes the Go test and adds two checks to `vergo.yaml`. It overwrites nothing.
4. Fill in each `TODO`. Read the state back from the code. Never compute it in the test, because the test then compares the model with itself.
5. Run `vergo verify`.
6. Show that the test can fail. Put a likely bug in the code and run `vergo verify` again. Then undo exactly that edit.

`-omit a,b` leaves out variables that only the model has. The test then says nothing about them, so ask the person before you use it.

A test tries only steps that the model allows. If the code must refuse a request, the model needs an action for the refusal that leaves the state as it is. If the code promises something about calls at the same time, the model needs an action that makes two calls at once. Say in your report which of these the model leaves out.

- **The library needs Go 1.25** and raises an older `go` line in `go.mod`. If other people import the module, put the model and the test in a [nested module](https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md#keep-the-test-in-a-module-of-its-own).
- **A server on a real address**, such as a database, must start before `mbt.Run` and not in `Reset`, or no step ends. Its clock does not follow the test. See [databases and other servers](https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md#databases-and-other-servers).
- **A server written in Go** can often run whole inside the test, without its listener. Leases then expire in no time, and a step can restart it. See [run a whole server in the test](https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md#run-a-whole-server-in-the-test).
- **After a change of the model**, `vergo regress update -target ID` computes the saved failures again. If it says that the model no longer allows one, ask the person before you delete the file.

## Use the parts that Vergo has

`vergo model add` lists ready-made model parts for messages that get lost or overtake each other, connections that break, servers that crash, leases and deadlines. `vergo model add NAME -dir DIR` copies one next to your model. Prefer them to your own.

On the Go side, `pkg/simnet` holds the messages of the code until the test delivers or loses them, and `pkg/simclock` gives the test control over time, with timers, tickers, sleeps and context timeouts. For code that uses `net/http`, gRPC or TCP, `simnet.Streams` replaces only the listener and the dialer, so test the real client and server. [Test code that sends messages](https://github.com/nickethier/vergo/blob/main/docs/quint-messages.md) shows whole examples.

## Read the result

- **The model breaks its own invariant.** The design is wrong, or the model is. Show the person the steps.
- **The code and the model disagree.** The output lists every step up to the difference. Either one can be wrong. If there are more than eight steps, run the `vergo shrink` command from the output first, because fewer steps are easier to understand and explain. Fix the code if it is the code, and ask the person if it is the model. After the fix, run the `vergo regress add` command that the output shows, to keep the steps as a test.
- **A pass** covers the runs that were tried. It is not a proof. Report how many runs there were, and every action listed as never tested.

`vergo hunt -target ID -time 10m` tries new random runs until one fails or the time is over. Offer it after a larger change to code that has a model, or when the person suspects a bug that `vergo verify` does not show. It takes as long as you tell it to, so run it in the background. If it finds nothing, report how many runs it tried, and that this is not a proof.

More: [Quint testing](https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md)
