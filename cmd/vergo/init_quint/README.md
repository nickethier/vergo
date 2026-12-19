# Find and fix a missed deadline

Run these commands from the Go module root with Go 1.26+, a race-capable
toolchain, Quint 0.35 and Vergo on PATH. The starter deliberately contains
an off-by-one error in Go. The scaffold left your go.mod untouched.

## Set up the dependency

Use the same Vergo checkout as the CLI. Set VERGO_SRC to its absolute path.

```sh
go mod edit -replace=github.com/nickethier/vergo="$VERGO_SRC"
go mod tidy
vergo plan
vergo inspect -target deadline-go -test TestDeadlineMBT
vergo verify
```

Inspection runs trusted Go test code. It stops at `mbt.Run` and shows
three generated-trace requirements, including “busy twice”. Verification
then evaluates the campaign.

The model allows one outstanding request and one deferral. It samples
20 executions of up to nine steps with seed 42. The deadline counts polls.
There is no guarantee that another poll occurs or how much wall time passes.

## Inspect the expected failure

The model should pass and deadline-go should fail. Find the saved
`.vergo/failures/mbt-*.itf.json` path and assign it to CASE.

```sh
vergo explain deadline-go
vergo replay -target deadline-go "$CASE"
```

Replay should diverge again. Look for two consecutive `poll` actions
with `busy` set to true in the timeline. Two busy
polls in a row must finish the request, but Go still has pending set.
In quintstarter/request.go change `r.Polls > 2` to `r.Polls >= 2`.

## Preserve the reviewed case

```sh
vergo replay -target deadline-go "$CASE"
vergo regress add -target deadline-go -expect itf "$CASE"
vergo regress check -target deadline-go
vergo verify
vergo status
```

Commit the new regression with the repair. The generated coverage gates
still require fresh witnesses. Replay and promotion alone issue no passing
receipt. Successful verification covers sampled model and Go executions.
