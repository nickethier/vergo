# ![Vergo — Go beyond tests.](docs/assets/vergo.jpg)

**Vergo checks whether a rule holds for every input covered by a Go function’s contract.** It builds an executable model from your Go code and uses Lean 4 to check a proof against that model. Commit the contract and proof alongside your code, then rerun the check whenever the implementation changes.

[Try it](#try-it) · [Adopt in a Go module](#adopt-in-a-go-module) · [Run in CI](#run-in-ci) · [Continuous integration](#continuous-integration) · [Examples and CLI reference](docs/examples.md) · [What a pass means](#what-a-pass-means)

## Can this check admit more work than we have capacity for?

```go
func FitsWrap(capacity, used, requested uint64) bool {
    return used+requested <= capacity
}
```

With 90 units in use and a capacity of 100, a request for 10 fits and a request for 11 fails. Both tests pass. Now request the largest possible `uint64`. The sum wraps to **89**, and the check admits the request.

The rule we want is simple. A request should succeed exactly when the **actual total**, before any wraparound, fits. Write that rule once as a [contract](examples/scalars/Fits.json) and use it to check a [different implementation](examples/scalars/scalars.go).

```go
func Fits(capacity, used, requested uint64) bool {
    return used <= capacity && requested <= capacity-used
}
```

The first comparison makes subtraction safe. The second compares the request with the space left. The [proof](examples/scalars/Fits.proof) covers every combination of the three `uint64` inputs, including cases where usage already exceeds capacity.

## Try it

With Go 1.26.12 and Lean 4.22.0 on your `PATH`, run these commands from the Vergo checkout. If you use elan, install the [pinned toolchain](lean-toolchain) with `elan toolchain install leanprover/lean4:v4.22.0`.

```sh
go build -o ./vergo ./cmd/vergo

./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615

./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
```

- **`model_refuted`** means Lean confirmed that the input you supplied violates the contract. A successful `witness` exits zero.
- **`model_proved`** means Lean checked the proof for the corrected model across the contract’s entire input range.

A failed proof leaves the question open. The code might be wrong, the contract might omit an assumption, or the proof might need work.

## Where Vergo fits

Start with a small decision where a mistake would be expensive and the rule is easy to state independently of the code. Keep tests and fuzzing for callers, integration behavior and cases you haven't thought to specify.

| Engineering question | Example | What the proof covers |
| --- | --- | --- |
| Can a rejected request change quota? | [Quota.Take](testdata/module) | Rejection preserves state. Success deducts exactly the request. |
| Can a sequence of operations lose capacity? | [Reservation state machine](examples/reservation) | Across every finite sequence of reserve, commit, release and cancel, the three buckets still sum to the original capacity. |
| What happens with duplicate keys? | [Binary search](docs/ordered.md) | For sorted `uint64` inputs, search returns the earliest insertion point and reports membership correctly. |
| Can a sort silently drop a duplicate? | [Slice sorting](docs/mutation.md#sorting-replay) | Under the documented size bound, the result is sorted and preserves the count of each value. |
| Can a mixed flag pass as a valid page? | [bbolt page headers](docs/milestone-7-results.md) | For a stable, non-nil page, the classifier accepts exactly four values. It rejects combinations like `0x03`. |
| Can an increment corrupt another field? | [bbolt header updates](docs/milestone-8-results.md) | The sequence wraps at 64 bits and the bucket root stays unchanged under exclusive access to a non-nil receiver. |
| Can the verifier report success on an incomplete run? | [Vergo’s own checks](docs/examples.md#check-vergo-itself) | The acceptance decision requires a positive check count, matching totals and zero failures. The counting logic has separate tests. |

Vergo supports a subset of Go. Value methods, direct helper calls and small records are good starting points. Vergo also supports [read-only pointer methods](docs/modules.md#read-only-pointer-methods) on flat records with a stable, non-nil receiver. Dynamic dispatch remains unsupported. Selected loops and slice algorithms have [specialized profiles](docs/examples.md#choose-a-profile).

## Adopt in a Go module

Install the CLI with `go install ./cmd/vergo` from this checkout and put the Go bin directory on your `PATH`. Your module needs no Vergo dependency. To replay a complete example first, run `(cd testdata/module && vergo verify)`.

### 1. Find a candidate

In your own module, run the following. Replace `.:Quota.Take` with a selector from the scan.

```sh
vergo doctor
vergo scan ./...
vergo explain .:Quota.Take
```

`scan` works without Lean. It lists functions Vergo can model for this build and reports the first blocker for unsupported code. Use `explain` to review how inputs and results are represented before deciding what to prove.

### 2. Agree on the rule

For a module with no manifest yet, initialize it and register the target.

```sh
vergo init
vergo add .:Quota.Take --name take
vergo verify take
```

**Expect the first check to fail.** The scaffold gives you two files to complete. Writing a new proof requires Lean. Running an existing proof only requires the toolchain.

- In `verify/take/Contract.lean`, define the behavior reviewers expect. For example, should a request for exactly the remaining quota succeed? The [example contract](testdata/module/verify/Take.lean) says yes.
- In `verify/take/Proof.lean`, show why the generated model meets that contract. A teammate or coding agent can work on the [proof](testdata/module/verify/TakeProof.lean) while reviewers keep the contract fixed.

Rerun `vergo verify take`. If it fails, use `vergo verify take --json` for diagnostics. The [module guide](docs/modules.md) walks through both files. For more complex proofs, [inspect the steps that need justification](docs/obligations.md) alongside their Go source locations.

### 3. Review changes against the same contract

For a refactor, rerun the existing proof first. If the proof depends on the old implementation, update it against the same rule. If the intended behavior changes, review the contract change explicitly.

In the [quota experiment](docs/milestone-5-results.md), changing `<` to `<=` broke both the method and machine proofs. Reversing the operands and the comparison together preserved both proofs.

## Run in CI

Commit `vergo.yaml`, contracts, proofs and helpers. Ignore `.vergo/`. Pin the toolchains and use a trusted Vergo binary in a clean job. Lean files can execute code, so isolate untrusted contributions from secrets and write credentials.

```sh
set -e
vergo doctor
vergo verify --json > vergo-report.json
```

Keep the exit status and archive the report. Check that the expected targets and platforms are present. Removing a target from the manifest can leave the remaining checks green. Locally, `vergo status` reports whether previous results are current. CI should always run a fresh `verify`.

## Continuous integration

Pull requests and pushes to `main` run [`.github/workflows/ci.yml`](.github/workflows/ci.yml). The lint job fails when `gofmt -l .` prints a path, then runs `go vet ./...` and staticcheck v0.8.2. The verify job runs `sh scripts/verify.sh` on `ubuntu-latest` with `GOARCH` set to `amd64` and to `386`. Both jobs install Go 1.26.12 and set `GOTOOLCHAIN=local`. Lean comes from elan and the toolchain file [`lean-toolchain`](lean-toolchain).

From a checkout with those toolchains on `PATH`, reproduce the verify job with:

```sh
sh scripts/verify.sh
```

Export `GOARCH=amd64` or `GOARCH=386` before the script to match one CI leg. The script prints the Go version, requires Lean 4.22.0, runs `go mod verify`, `go vet ./...`, `go run ./cmd/vergo verify`, and `go test -count=1 -timeout=60m ./...`. On a host that cannot run linux/386 binaries, install a runner such as QEMU i386 and put it on `PATH` as `go_linux_386_exec`. The [regression gate](docs/consolidation.md#regression-gate) describes that runner.

## What a pass means

Vergo reads the selected Go function and its supported dependencies, translates them into a program Lean can run, and checks two things.

1. **Translation agreement.** The generated model agrees with Vergo’s interpreter for the translated program. Where supported, `validate` checks this alone. Even the [loop that skips an addition](docs/examples.md#verify-a-loop) passes this step.
2. **Behavior.** `check` also asks Lean to verify the proof against the selected contract. `verify` runs the configured checks across your module’s target and platform matrix.

The guarantee applies to the model under the contract’s assumptions. You still rely on Vergo’s Go extraction, translation and interpretation of Go behavior. A proof about a reservation method leaves concurrency, persistence, callers and the compiled binary outside its scope.

[Trust boundary](docs/consolidation.md#what-lean-checks) · [CLI examples](docs/examples.md) · [Standard library coverage](docs/roadmap.md) · [Research findings](research/findings.md)

The Scholar pays homage to the Go gopher designed by Renée French.
