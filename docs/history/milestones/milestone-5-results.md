# Milestone 5 module workflow
Historical, not current behavior.

[User guide](../../modules.md) · [Plan](milestone-5.md) · [Example module](../../../testdata/module)

The standalone example verifies [Quota.Take](../../../testdata/module/verify/Take.lean) and [dispatch over Take and Reset](../../../testdata/module/verify/Events.lean). Taking exactly the remaining capacity must succeed and leave zero. An excessive request must leave the quota unchanged. Reset returns the zero state.

## Reproduce the boundary experiment

Install Vergo using the [module guide](../../modules.md). From the Vergo checkout, work in a disposable copy so that the committed examples remain intact.

```sh
trial=$(mktemp -d)
git archive HEAD:testdata/module | tar -x -C "$trial"
cd "$trial"
vergo verify
```

The following replay used Go 1.26.12 and Lean 4.22.0 on linux/amd64 with unchanged contracts and proofs. Edit the guard in the copy and rerun `vergo verify` after each change.

| Guard | Observed outcome |
|---|---|
| `n > q.Remaining` | Both properties proved |
| `q.Remaining < n` | Both properties proved |
| `q.Remaining <= n` | Both checks returned `proof_error` |

For one remaining unit and a request for one, the last version rejects the request and retains the unit. That input explains why the property fails. A tactic failure on its own cannot identify a counterexample.

Use `vergo status` to inspect the last evidence and `vergo verify --json` to generate fresh results for automation. Review both the property and its scope before relying on a passing result.
