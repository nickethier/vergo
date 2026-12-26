# Compare hashicorp/raft with a model

This example tests a library that Vergo's authors did not write. It runs three
[hashicorp/raft](https://github.com/hashicorp/raft) servers, unchanged, and
checks after every step that they are in the state that a Quint model expects.

- [`raft.qnt`](raft.qnt) is the model: elections, votes, log replication,
  commits, and restarts that keep only what is on disk.
- [`cluster_test.go`](cluster_test.go) gives raft a network that holds each
  message until the test delivers it, answers it or loses it.
- [`raft_mbt_test.go`](raft_mbt_test.go) maps the model's steps to raft.
  `vergo connect` wrote its first version.

## Run it

You need Quint, which `vergo setup -quint` installs. From this directory:

```sh
vergo verify
```

This takes about a minute. A pass means that raft and the model agreed in 150
random runs of 80 steps. It is not a proof.

## What is compared

- For each server: role, term, vote, known leader, log, commit index and the
  commands that its application received.
- The content of each message, such as the entries that a leader sends and the
  answer to a request for a vote.

The test also fails if the runs miss a situation where consensus code tends to
break: a command that reaches an application, a server that drops entries that
were never committed, or two servers that both believe they lead.

## What is left out

- Timers. The test starts an election with raft's `TimeoutNow` message, the one
  a leadership transfer uses. Voters treat such an election differently: they
  vote even if they know a leader.
- Pre-vote, heartbeats, pipelining, snapshots, membership changes and disk
  errors.
- Interleavings inside one server. A step runs until raft has nothing left to do.

## See it fail

Copy raft from the module cache, break it and point `go.mod` at your copy.
For example, remove `&& quorumMatchIndex >= c.startIndex` in `commitment.go`.
A leader then commits entries of an earlier term too soon.
