# A TTL lease with fencing tokens

A coordinator grants a lease to one of two clients. Each grant carries a token
that increases. The store rejects a write whose token is older than the newest
one it accepted.

## The property

An expired holder cannot overwrite a later writer. The tests also require the
model to reach expired leases and stale writes.

## The model

[`verify/lease.qnt`](verify/lease.qnt) is the model.
[`lease_mbt_test.go`](lease_mbt_test.go) connects it to the Go code.

## Run

From the repository root:

```sh
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./examples/concurrent/lease
```

## Expected outcome

The test passes when Quint is installed. Without Quint it skips, except
`TestLeaseRegressionReplay`, which replays a saved failure. See
[concurrent/README.md](../README.md).
