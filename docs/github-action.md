# Run Vergo on pull requests

The Vergo action checks your [Go rules](rules.md) on every pull request, can [test your code against Quint models](#test-against-quint-models), and explains the result on the run's summary page. Add `.github/workflows/vergo.yml` to your repository:

```yaml
name: Vergo

on:
  pull_request:
  push:
    branches: [main]

permissions:
  contents: read

jobs:
  rules:
    runs-on: ubuntu-latest
    timeout-minutes: 30
    steps:
      - uses: actions/checkout@v7
        with:
          fetch-depth: 2 # to see which rules the pull request changes
          persist-credentials: false
      - uses: actions/setup-go@v7
        with:
          go-version-file: go.mod
      - uses: nickethier/vergo@v0.5.0
```

The version of the action is also the version of Vergo that checks your rules. To pin it to exact code, use the full SHA of the release's commit instead of the tag.

The `push` trigger lets pull requests reuse the Lean download. GitHub shares a cache with every pull request only if it was saved on the default branch.

## What it tells you

| Section | Meaning |
| --- | --- |
| **This pull request changes ... rules** | Rules that were added, changed or removed. A rule also counts as changed when test code it uses changes, such as a helper that decides which inputs it covers. Comments and layout do not count. |
| **Broken** | The rule is false for a real input, which is shown. |
| **Not proved yet** | There is no failing input so far and no proof either. The reason is shown. |
| **Proved, but may say too little** | The rule holds, but it calls none of your code, is always true, or can wrap around. |
| **Proved** | The rule holds for every input, according to Vergo's model of the code. |
| **What these proofs assume** | What Vergo takes for granted, such as how Go rounds floating-point numbers. |

The comment above each rule is shown with its result, so write it for the people who review the pull request. Broken, unproved and blocked rules are also marked in the changed files.

**The check fails** when a rule is broken or not proved, or when Vergo cannot check the rules. A changed or removed rule never fails it, because only you can say whether the change is right. A module without rules passes with a note.

## Options

| Input | Default | Meaning |
| --- | --- | --- |
| `working-directory` | `.` | Directory of the Go module |
| `packages` | `./...` | Package patterns to check, separated by spaces |
| `quint` | `false` | `true` also runs the checks in `vergo.yaml` that use a Quint model |
| `allow-unproved` | `false` | `true` passes when rules are unproved or blocked. A broken rule still fails |

The outputs are `summary`, the summary as Markdown, and `report`, the path of the JSON result.

The action needs Go 1.26 or newer and a Linux or macOS runner. Changes to it are tested on Linux only. On macOS we tried it once, on an Intel Mac with the source of v0.4.0 and a Quint model, and it gave the same result. It checks Go rules and, with `quint`, the targets in `vergo.yaml` that use a Quint model. For the other targets, see [Run in CI](../README.md#run-in-ci).

## Test against Quint models

This option needs v0.3.0 or newer.

```yaml
      - uses: nickethier/vergo@v0.5.0
        with:
          quint: true
```

The action runs each `quint` and `go-conformance` target in `vergo.yaml`, with the targets they need. [`vergo connect`](quint-testing.md#connect-your-own-model) creates these targets for a model.

- When your code and the model disagree, the summary shows the steps that led there. The check fails, also with `allow-unproved`.
- Model actions that no run reached are listed as never tested. This does not fail the check.
- If a pull request changes a model, `vergo.yaml` or a test that drives your code, the summary names the file. A weaker model is easier to pass.

The runs are the same each time if the seed is fixed, as it is in what `vergo connect` writes. The race detector needs a C compiler, and a bounded check with `bmc_backend: apalache` needs Quint, which the action then installs, and Java 21. GitHub's Linux runners have the compiler and Java.

## Pull requests from forks

Vergo runs the code it checks, so a pull request from a stranger runs their code on your runner. The workflow above keeps that harmless:

- **Use `pull_request`.** For a fork, GitHub then gives the job a read-only token and no secrets. The action refuses to run on `pull_request_target`, `workflow_run` and `issue_comment`, where the same code could get write access and secrets.
- **Pass no secrets to this job**, and keep `permissions` at `contents: read`. The action itself uses no token.
- **Use GitHub's own runners.** Code from a fork can leave something behind on a runner that you host.

Lean is saved to the cache before any code from the pull request runs, and Vergo checks the Lean download against a fixed SHA-256.

As with any test, the code under test could fake its own result. Read the changes, not only the check.

## Add a comment to the pull request

The summary needs no write access. If you also want the result as a comment, add a second job. It updates one comment instead of adding a new one each time.

```yaml
  rules:
    # ... as above, plus:
    outputs:
      summary: ${{ steps.vergo.outputs.summary }}
    steps:
      # ...
      - uses: nickethier/vergo@v0.5.0
        id: vergo

  comment:
    needs: rules
    if: always() && github.event_name == 'pull_request'
    runs-on: ubuntu-latest
    permissions:
      pull-requests: write
    steps:
      - uses: nickethier/vergo/comment@v0.5.0
        with:
          summary: ${{ needs.rules.outputs.summary }}
```

Keep it a separate job. Only this job can write, and it never runs code from the pull request. A pull request from a fork gets no comment, because GitHub gives it no write access. Its result is still in the job summary.
