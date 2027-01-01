# Find and fix a missed deadline

A request stays pending until a poll finishes it. A busy poll may defer the
request once. The second poll must complete it. The Go code in this folder
misses that second busy poll on purpose.

The model allows one outstanding request and one deferral. It samples 20
executions of up to nine steps with seed 42. The deadline counts polls. There
is no guarantee that another poll occurs or how much wall time passes.

## The bug

In `deadline/request.go`, `Poll` completes the request when `r.Polls > 2`.
Two busy polls leave `Polls` at 2, so the request stays pending. The model
expects it to finish.

## The model

[`deadline/deadline.qnt`](deadline/deadline.qnt) has actions `submit` and
`poll`. The invariant `timely` says that `polls` never exceeds 2, and that a
request is not still pending after the second poll.

[`deadline/request_test.go`](deadline/request_test.go) connects the model to
the Go code. `vergo.yaml` checks the model, then the code against it.

## Run

You need Quint, which `vergo setup -quint` installs. From this directory:

```sh
vergo verify
```

## Expected outcome

The model passes. `deadline-go` fails. Look for two consecutive `poll` actions
with `busy` set to true. After the second one:

```text
pending   model false   code true
```

Find the saved `.vergo/failures/mbt-*.itf.json` path and assign it to `CASE`.

```sh
vergo explain deadline-go
vergo replay -target deadline-go "$CASE"
```

In `deadline/request.go` change `r.Polls > 2` to `r.Polls >= 2`. Then:

```sh
vergo replay -target deadline-go "$CASE"
vergo regress add -target deadline-go -expect itf "$CASE"
vergo regress check -target deadline-go
vergo verify
```

After the fix, `vergo verify` passes both targets. A pass covers the runs that
were tried. It is not a proof.

This example sets `race: false` in `vergo.yaml` because its code starts no
goroutines. Leave that line out for a service that does.
