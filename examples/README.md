# Examples

Each folder is a small program you can run. Start with the refund rule or the
deadline model. The rest show contracts in Lean, concurrent code, and services
that talk over a network.

Clone this repository, install Vergo, and follow the README in the folder.

## Start here

| Example | What you check | Command |
| --- | --- | --- |
| [rules/refund](rules/refund) | A refund never exceeds what is left of the payment | `cd examples/rules/refund && vergo verify ./...` |
| [models/deadline](models/deadline) | A request finishes by the second poll | `cd examples/models/deadline && vergo verify` |

The refund folder holds the fixed code. Its README shows the wrapping version
and the input that breaks it. The deadline folder holds the buggy code.
`vergo verify` fails until you change `r.Polls > 2` to `r.Polls >= 2`.

Proofs need Lean. Model tests need Quint. `vergo setup` installs Lean.
`vergo setup -quint -lean=false -guide=false` installs Quint.

## Rules and Lean contracts

| Example | What it covers |
| --- | --- |
| [scalars](scalars) | Capacity checks, wrapping addition, and a quotient |
| [sum](sum) | A byte loop that sums `0` through `n-1` |
| [search](search) | Lower bound on a sorted slice, with and without a helper |
| [records](records) | A quota step that a policy can freeze |
| [reservation](reservation) | Reserve, commit, release and cancel on a fixed pool |
| [automatic](automatic) | Composition of small functions |
| [move](move) | A transfer and two transfers in a row |

These packages live in the repository module. Run the commands in each README
from the repository root, unless the README says otherwise.

## Concurrent code and models

| Example | What it covers |
| --- | --- |
| [concurrent/lease](concurrent/lease) | A TTL lease with fencing tokens |
| [concurrent/workqueue](concurrent/workqueue) | A bounded worker pool |
| [concurrent/transfer](concurrent/transfer) | A two-phase ledger, proved and tested against a model |

See [concurrent/README.md](concurrent/README.md) for how to run the tests.

## Distributed services

| Example | What it covers |
| --- | --- |
| [distributed/counter](distributed/counter) | A counter whose messages can get lost |
| [distributed/payment](distributed/payment) | Paying once over HTTP |
| [distributed/grpc](distributed/grpc) | A gRPC service on a network that breaks |
| [distributed/outbox](distributed/outbox) | A durable outbox |
| [distributed/probe](distributed/probe) | Heartbeats at the deadline |
| [distributed/fenced](distributed/fenced) | A lease with an expired writer |
| [distributed/raft](distributed/raft) | Three hashicorp/raft servers |

`grpc` and `raft` are modules of their own. Run `vergo verify` in those
folders. The others run from the repository root against `vergo.yaml`.
