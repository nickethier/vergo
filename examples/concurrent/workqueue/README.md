# A bounded worker pool

The queue accepts unique keys, parks a submit while the queue is full, honors
cancel, and drains remaining work on `Close`.

## The property

A canceled submit does not leak a key. Close does not drop queued work. A
retry does not run the same key twice. The tests require those situations to
appear in the generated runs.

## The model

[`verify/workqueue.qnt`](verify/workqueue.qnt) is the model.
[`queue_mbt_test.go`](queue_mbt_test.go) connects it to the Go code.

## Run

From the repository root:

```sh
VERGO_REQUIRE_QUINT=1 go test -race -count=1 ./examples/concurrent/workqueue
```

## Expected outcome

The test passes when Quint is installed. Without Quint it skips. See
[concurrent/README.md](../README.md).
