# Testing and CI Strategy

Vergo's test suite is organized into four tiers so day-to-day milestone work does not depend on expanding external repositories like `bbolt`.

CI does not run on pull requests. It runs on main after each merge, every night and before a release. Whoever merges a pull request runs the tests that fit the change first.

## Before you merge

1. Merge the current `main` into your branch locally. Then build, vet and test that result, because two changes that pass alone can break each other:

   ```sh
   go build ./... ./pkg/... && go vet ./... ./pkg/... && python3 scripts/check-docs.py
   ```

2. Run what the change needs. If it fits several rows, do all of them.

   | Change | Run |
   |---|---|
   | Documentation, website | Nothing more. For the website, also `go test ./cmd/vergo -run Site` |
   | Commands, reports | All tests of the packages you touched, and the tests in `cmd/vergo` that cover the command |
   | Quint side | The tests of the packages you touched. For the bounded check, with Quint, Java 21 and `VERGO_REQUIRE_QUINT=1` |
   | Prover, proof libraries | The rule tests of that feature, with Lean, and `go run ./internal/rulebench -native -run REGEXP` for the benchmark rules it should affect |
   | Compiler, models, contracts | The conformance suite and rule tests of the feature, with Lean, and the tests of `internal/core`. Compare the [frozen models](#tier-4--live-stdlib-proofs--real-world-corpus). [Hunt](#hunt-for-wrong-models) in the folders of `internal/hunt/testdata` near the feature, and in about 20 functions of your own that combine it with copies of structs, closures and helpers |
   | `stdlib/` | `go build -o /tmp/vergo ./cmd/vergo && sh scripts/verify-stdlib.sh /tmp/vergo` |
   | Workflows, release scripts | The changed workflow, started on your branch |

   For the compiler, the prover and contracts, also have a second agent try to make Vergo prove a false rule.

3. Fill in the Verification section of the pull request: the commit you tested, each command with its result, and what you did not run. Never write down a command that you did not run. After a later push, test again and update it.

To run everything on a branch, start **Vergo CI** there with `gh workflow run verify.yml --ref BRANCH`. That is for large changes. Runners are scarce, and nobody has to wait for it.

## Failures on main

`.github/workflows/main-failures.yml` opens an issue with the label [`main-failure`](https://github.com/nickethier/vergo/issues?q=is%3Aissue+is%3Aopen+label%3Amain-failure) when a workflow fails on main, including the nightly run and the hunt. There is one issue for each failed job and step, also if the job runs in two workflows, as the hunt does. If it is open already, the new run becomes a comment. It lists the merges since the last run that passed.

To handle one:

1. Assign the issue to yourself, or comment that you are on it, so that nobody does it twice.
2. Repeat the failure on the newest main, with only the failed test. If it passes there, run it several times to see if it is unstable.
3. Find the cause: run that test on each listed merge.
4. Fix it, or revert the merge if the fix takes more than about two hours. Revert first if main does not build or if Vergo may prove a false rule.
5. Close the issue from the pull request with the fix. Say in it what caused the failure.

- **A later run that passes is no reason to close an issue.** The hunt tries other functions each time, and the coverage run compares only with the page before it. Add a function that the hunt found to `internal/hunt/testdata/found`.
- **Never skip or weaken a test to get a green run.** An unstable test keeps its issue until it is stable.
- **An open issue blocks a release.** The [release workflow](releasing.md) checks for them.

## Comparing verification changes

### Calls with shared state

Reuse the existing typed lowering, frame bindings and effect checks. Resolve a concrete callee on each reachable path before using its effects. Keep pointer identity distinct from a snapshot of its contents, including through copies and helper calls. A typed nil inside an interface is distinct from a nil interface. Preserve the order of reads, writes, errors and panics.

| Case | Required observation | Negative control |
|---|---|---|
| Reader shared by helpers | Return values, cursor, unread eligibility and destination bytes after each call, including short reads and EOF | A false claim about bytes consumed |
| Request with pointer fields | Dynamic target, nil behavior and values visible through aliases before and after the call | An implementation that writes through an alias or retains the pointer |

Unresolved targets, aliasing or escapes must block any optimization that depends on their absence. Use ordinary validated IR and existing assumption reporting. Compare native Go with the model and challenge each proof with a deliberately false variant. Distinguish a concrete counterexample from a refusal to translate or a timeout.

### Timing and evidence

Record the revision, Go and Lean versions, target, workload, policy, cache state, trial and budget with each result. Separate empty-cache setup, first verification and unchanged warm verification. Repeat default-budget and explicit retry runs on matching inputs. Include a false control for each workload.

Use elapsed wall time in nanoseconds for machine-readable measurements. Report library compilation separately from proof time. Label overlapping intervals and leave unavailable phases absent. Never infer tactic time by subtracting import or process startup from a total. Use the existing proofbench results where applicable. Keep cold and warm outcomes, assumptions and audited evidence comparable before claiming a speedup.

Inventory native lowering, checked derivations, witnesses, unresolved and unsupported cases separately. For modular checks distinguish caller coverage, implementation, safety and imported guarantees. A cached candidate must pass the current checker again. Neither experiment supplies a production verification receipt.

## Supported Go Releases

Vergo supports the **two latest major Go releases** (`N-1` and `N`), currently **Go 1.26.12** and **Go 1.27.5**.

- `go.mod` targets `N-1` (`go 1.26.0`). The [library for model tests](quint-testing.md) in `pkg` is a module of its own and targets `go 1.25.0`, so that adding it does not force a newer Go on a library. The `library` job tests it on Go 1.25.
- Test fixtures generate their `go.mod` files through `internal/testutil.GoMod` rather than hardcoding Go versions across test files.
- `internal/core/zone.go` verifies `net/netip` sentinel handles (`z0`, `z4`, `z6noz`) structurally from SSA rather than pinning a single stdlib file hash.
- When a new Go major release ships, bump `internal/testutil.MinGoVersion`, `go.mod`, the CI matrix and the [release workflow](releasing.md#versions-and-go-releases) together.

## Test Tiers

### Tier 1 — Fast Compiler & Semantics (No Lean)

Runs on **both** `1.26.12` and `1.27.5` on main (`fast` job in `.github/workflows/verify.yml`):

```sh
go mod verify
go vet ./... ./pkg/...
go test -count=1 ./... ./pkg/...   # without lean in PATH
```

CI runs the same tests with `go run ./internal/citest`, which runs several at a time.

Covers SSA lowering, validation, effect classification, render-plan derivation, blocker diagnostics (`TestConformance/*/scan`), native Go vs. IR evaluator differential tests (`linux/amd64` and `linux/386`), and CLI/evidence workflows.

### Tier 2 — Core Lean Verification & Capability Conformance

The self-verification runs on **both** `1.26.12` and `1.27.5` on main (`self-verify` job in `.github/workflows/verify.yml`). The tests run on **`1.27.5`** on main (`core` job) and on **`1.26.12`** every night (`core` job in `.github/workflows/nightly.yml`):

```sh
go run ./cmd/vergo verify
go test -count=1 ./... ./pkg/...   # with lean in PATH
```

After self-verification, one matrix job runs the [pinned scalar corpus](../internal/proofbench/corpus.json) with `go run ./internal/proofbench/run -repeat 1 -fresh 1`. One Lean worker rejects a deliberately mismatched proposition and then checks the same goals using text and direct expressions. A fresh process checks each text goal again. Both paths must produce the expected outcomes, including a counterexample to the overflow rule. CI records timings in the job log. The experiment writes no verification receipts and sets no speed threshold.

CI splits the tests across runners with `internal/citest`, which runs each test in its own process, several at a time. It works locally too, and is faster than `go test` on a machine with several cores:

```sh
go run ./internal/citest                 # every test, one per CPU at a time
go run ./internal/citest -shard 1/3      # what the first of three runners would do
```

Run it without `quint` in PATH, as the `core` job does. The `quint` job runs the packages with Quint tests on its own, with the race detector:

```sh
go run ./internal/citest -race -j 6 ./pkg/shared/quint ./examples/distributed/...
```

#### Modules in this repository

The `vergo` command and the [library for model tests](quint-testing.md) in `pkg` are two modules that are released together. The root `go.mod` requires a version of the library, and `go.work` takes that version from the checkout, so `go build ./cmd/vergo` needs no setup and a change can touch both. Two things follow:

- **The other modules in this repository are on their own.** Those that people run by hand, such as `stdlib` and `examples/distributed/raft`, have a small `go.work` that keeps the one in the root from applying. In the rest, mostly in `testdata`, Go says that the directory "does not contain modules listed in go.work". Set `GOWORK=off` there, also to run `vergo`. The tests do so themselves. `./...` in the root leaves out `pkg`, so add `./pkg/...`.
- **`go install github.com/nickethier/vergo/cmd/vergo@main` can fail between releases.** It ignores `go.work` and downloads the last released library, which may lack what the command on main needs. Between the pull request that raises the version and its tags, it always fails, and so does `go mod tidy` in the root. To try main, clone the repository and run `go install ./cmd/vergo`.

Code that both modules need is in `pkg/shared`. Other modules can import it, because Go has no way to share it with the command only, but it is not for them.

Vergo runs models with goint, which is a library. Its version is in `pkg/go.mod` and, as a test checks, in `GointVersion` in `pkg/shared/quint/goint.go`. It comes from [a fork](https://github.com/nickethier/goint), whose `FORK.md` says how it differs from the original. Only Apalache needs Quint, which `.github/workflows/install-quint.sh` installs, and Java 21. Tests that compare it with goint leave that part out without them, or fail with `VERGO_REQUIRE_QUINT=1`. Before the first such run on a machine, run `quint verify` once by itself. It downloads Apalache, and two downloads at the same time break each other.

A new test joins a shard automatically. The `core-complete` job then fails unless every test ran exactly once across the shards. `internal/citest/seconds.txt` holds rough durations that keep the shards even. Update it from the times in the CI log when one shard runs much longer than the others, and give a new test of a minute or more its own line. A test requires the lines to be sorted by name.

Most of the time goes to Lean, and most changes leave most Lean files as they were. So every test still runs, but Lean does not check the same input twice: `internal/leancache` returns the result of the last run on `main`, or of an earlier run on the same branch. An input is the Lean version, the arguments, the source and every compiled module next to it, so a change that alters any of these runs Lean. The nightly run starts without earlier results and checks everything. It catches what a remembered result can hide, such as a proof that only just fits the time limit. [Releasing](releasing.md) needs a nightly run that passes on the same commit. The coverage workflow reuses its own results in the same way. The end of each shard's log says how many results it reused.

A proof that fails only on the older release shows up in the nightly run, not in Vergo CI. To check a change to release-specific code, start **Vergo Nightly** on its branch from the Actions tab.

Includes Vergo self-verification, core Lean agreement tests, and the **Capability Conformance Suite** (`TestConformance` in `cmd/vergo/conformance_test.go`).

### Tier 3 — Differential Matrix & Fuzzing

- Seed corpora for `FuzzIntegerEvalDifferential` and `FuzzLoadValidateRender` (`internal/core/fuzz_test.go`) run on every `go test`.
- Continuous fuzzing (`-fuzztime=30s` per target) runs in `.github/workflows/nightly.yml`.
- `internal/hunt` looks for wrong models: accepted functions whose model returns something else than compiled Go, so that Vergo could prove a false rule. **Vergo Hunt** (`.github/workflows/hunt.yml`) runs it for half an hour on new random functions, five times a day and in the nightly run. See [Hunt for wrong models](#hunt-for-wrong-models).

```sh
go test ./internal/core -run=^$ -fuzz=^FuzzIntegerEvalDifferential$ -fuzztime=30s
go test ./internal/core -run=^$ -fuzz=^FuzzLoadValidateRender$ -fuzztime=30s
```

#### Hunt for wrong models

```sh
go run ./internal/hunt -n 200 -seed 1      # one round of random functions
go run ./internal/hunt -time 20m -out found # new seeds until the time is up
go run ./internal/hunt -dir internal/hunt/testdata/found # functions that you wrote
go run ./internal/hunt -dir testdata/rules/shop -all     # all code of a package, also of another module
```

A round writes functions from the rules in `internal/hunt/grammar.txt`, which combine features such as aliased slices, closures, maps and errors. It removes the statements that Vergo refuses. Then it calls compiled Go and compares both models of each function, on its own and in a rule, on `linux/amd64` and `linux/386`. The IR evaluator runs all models and Lean runs some of them. A function that differs is made smaller and printed with the seed that repeats it.

With `-dir`, the package can have any exported functions whose inputs and results are numbers, Booleans, strings, slices, arrays or structs. An input can also be a pointer to a struct of the package, which only the rule covers, or an interface of the package, whose methods the tool then writes itself. This is the quickest way to check a new feature: write the cases that could go wrong and run them. Add rules for the feature to `grammar.txt`, so that every night combines it with the others. When you fix a wrong model, add its smallest function to `internal/hunt/testdata/found`.

Add `-all` to compare code that was not written for the hunt. The tool then works on a copy of the module and calls private functions, methods and functions with errors or pointers through functions of its own. A difference can also come from the assumptions, such as the order in which an unstable sort leaves equal elements, so read the code before you call it a wrong model.

The hunt compares only results. It says nothing about code that Vergo refuses, and it takes the assumptions in Vergo's reports for granted.

### Tier 4 — Live Stdlib Proofs & Real-World Corpus

- **Proofs about Go's own library** are in [`stdlib/`](../stdlib/README.md). `scripts/verify-stdlib.sh` checks all of them for one Go release. Tests that change the source or a proof and require Lean to notice have the build tag `stdlib` in `cmd/vergo/`.
  - Both run every night on **both** Go releases (`.github/workflows/stdlib.yml`, which `nightly.yml` calls). [Releasing](releasing.md) needs a nightly run that passes on the same commit, so these proofs gate every release.
  - A change to the prover or the translation can break one and still merge. The nightly run then fails. To check a change first, start **Go library proofs** on its branch from the Actions tab.
  - Vergo CI checks that `stdlib/vergo.yaml` lists every proof (`TestStdlibManifest`).
  - Local full replay: `sh scripts/verify.sh`. Only the tagged tests: `go run ./internal/citest -tags stdlib -only-tagged`.
- **Frozen `bbolt` benchmark** (57 targets / 114 checks) and a **Go `tip` canary** (allow-failure) run in `.github/workflows/nightly.yml` (and on-demand via `workflow_dispatch`).
- **Frozen M3 and M6 models** run on main (`frozen-models` job) and nightly. Locally: `export GOTOOLCHAIN=go1.26.12; go build -o /tmp/vergo ./cmd/vergo && python3 -B research/m6/compare.py /tmp/vergo`. A PR that changes emitted Lean must review and update the digests, following the [M6 steps](../research/m6/README.md) and [M3 notes](history/research/m3/README.md).

## The GitHub Action

`.github/workflows/action.yml` runs the [Vergo action](github-action.md) from the checkout on the modules in `testdata/action`: one whose rules hold, one with a broken rule and one whose code differs from its Quint model. It runs on main after each merge. `internal/action` writes the summary, and its tests cover changed rules, hostile text and the comment script without GitHub.

## macOS

`.github/workflows/macos.yml` runs on a Mac with Apple silicon and on one with Intel. A pull request runs a smoke test if it changes the workflow, [`try-macos.sh`](../.github/workflows/try-macos.sh) or the Lean install. The smoke test runs the newest released archive, then `vergo setup`, the refund example and `vergo verify` from the checkout. The full validation also compares the rules benchmark with Linux. It runs every night at 08:00 UTC. Before a release, start it by hand with **Run workflow**.

- [`try-macos.sh`](../.github/workflows/try-macos.sh) runs the newest released archive, then `vergo setup`, the refund example and `vergo verify` from the checkout.
- On the full run, `go run ./internal/rulebench -native` proves the [benchmark rules](rule-coverage.md) for the Mac's own platform, all of them across three Apple silicon jobs (using `-part 1/3`, `2/3` and `3/3`) and a subset on Intel. Each rule gets up to 15 minutes instead of 5, because GitHub's Intel Macs are slow. It fails and names the rule if one that is settled on Linux is not settled there. A rule that Vergo refuses only on Apple silicon has an `arm64` entry with the reason in [rules.yaml](../testdata/rules/rules.yaml). Add `-run REGEXP` to check only some rules.

GitHub sometimes has too few Macs. A job that it cancels with "not acquired by Runner" never started, so start it again.

Vergo's own test suite needs Linux. On a Mac, the tests that compare models with compiled Go fail with `exec format error` or `unsupported GOOS/GOARCH pair darwin/386`, because they run Linux programs.

## Coverage pages

Four pages are generated. The **Vergo Coverage** workflow (`.github/workflows/coverage.yml`) refreshes them on main after a merge and commits the result. Pull requests leave them alone, so that they do not conflict with each other.

| Page | Command | Needs |
|---|---|---|
| [Go language coverage](language-coverage.md) | `go test ./cmd/vergo -run TestLanguageCoverage -update-coverage` | |
| [Real module coverage](module-coverage.md) | `go run ./internal/modbench` | Network |
| [Rule coverage](rule-coverage.md) | `go run ./internal/rulebench` | Lean |
| [History index](history/README.md) | not generated | |

The two benchmarks print their page, so you can measure a local change without editing it. Vergo CI checks the outcomes of the language probes and that every benchmark rule is listed, but proves none of the benchmark rules. A rule that Vergo no longer settles therefore shows up after the merge: the refresh still commits the new page, then fails and names the rule. It also fails if Vergo proves a rule that is false.

Both benchmarks build Vergo with the `go.work` in the checkout being measured. For a revision without that file they set `GOWORK=off`. A workspace set by the caller or found in a parent directory cannot substitute a different library.

The refresh compares only with the page before it, so only the first run after a loss fails. The nightly run therefore also compares with the last release: `go run ./internal/rulebench -since v0.4.0` builds that version, tries it on every rule that the current code leaves open, and fails if it settles one. Because it runs the older version itself, it also covers rules that are newer than the release. The nightly run splits the rules over four computers with `-part 1/4` and so on. [Releasing](releasing.md) needs a nightly run that passes. If a loss is meant to stay, for example because the old model was wrong, give the rule a `lost` entry with the reason in [rules.yaml](../testdata/rules/rules.yaml).

The nightly run also compares the time of `vergo scan` with the last release. `go run ./internal/modbench -since v0.5.0` builds that version and scans the modules in [scan-time.yaml](../testdata/modules/scan-time.yaml) three times with each version, in turns. It fails if the fastest scan of a module takes more than 1.25 times as long as before. If the time is worth it, give the module a `slower` entry with the reason, and remove it after the next release.

To investigate a scan regression, use the same Go toolchain and prefetch the module dependencies. Run `vergo scan --json ./...` twice with the same initially empty `GOCACHE`. Repeat with fresh caches and report separate cold and warm medians and peak resident memory. Compare `result.packages` for candidate names, blockers and rule limits, and check the probe and generated counts in `result.stats`. Dependency loading can move between discovery and probing, so compare total time too. Profile the text command separately for suggestions, which JSON scans skip.

A refresh commit has no CI run of its own. [Releasing](releasing.md) accepts the run of the commit below it.

## Adding a Capability Conformance Suite (Milestones 12–22)

Each milestone should add a self-contained directory under `testdata/conformance/<milestone>_<capability>/`:

```text
testdata/conformance/m12_conditional_mutation/
  go.mod          # module example.org/vergo/conformance/m12, go 1.26
  vergo.yaml      # platforms: [linux/amd64, linux/386], targets + contracts/proofs
  suite.yaml      # expected candidates, expected blockers, and mutation challenges
  *.go            # positive probes and negative/blocker probes
  verify/*.lean   # frozen contracts and Lean proofs
```

`TestConformance` automatically discovers every `testdata/conformance/*/suite.yaml` and checks:

1. **`scan` (no Lean required):** every listed candidate is discovered and every listed blocker fails closed with the expected code on both `linux/386` and `linux/amd64`.
2. **`verify` + `status` (Lean):** every target in `vergo.yaml` validates translation, proves its contract, and records fresh evidence on both platforms.
3. **`challenges` (Lean):** each native Go witness passes on the original and fails on the mutation on `386` and `amd64`, marks receipts `stale`, validates translation on the mutant, and fails the frozen contract proof.

### Reviewing mutation coverage

Update [the independent inventory](../testdata/conformance/inventory) alongside a suite or manifest change. It has one file per suite, named after the suite's directory, so that pull requests with different suites do not conflict. It is kept outside the suite so that removing a challenge takes a second, visible change. Each manifest target must list its sorted challenge IDs or explain the remaining gap. For example, the stable map range suite challenges the sum and records why a single native run cannot establish which key comes first. A gap never counts as a challenge. Review removals explicitly, especially when replacing a challenge with a gap.

The starting inventory contains 32 suites, 103 targets and 82 source challenges across 72 targets. The remaining 31 entries identify missing direct source challenges. The Go-only tier reconciles identities and checks mutation metadata even when running one suite. Lean runs also require a passing native witness test before and after mutation, stale evidence, validated mutant translation and a frozen proof rejection on each width. Missing witness runs, host timeouts, errors outside the Proof module and recognized Lean resource, import, identifier or syntax failures are inconclusive and fail the test. The diagnostic filter is specific to the pinned Lean release. A rejected proof script is evidence that the script failed on the mutant. The separate native witness establishes the behavioral difference.

For a targeted replay, use both supported Go releases with Lean and 386 execution available.

```sh
go test -count=1 ./cmd/vergo -run '^TestConformance(Inventory|ProofRejection)?$/^m43_range$'
go test -count=1 ./internal/core -run '^(TestControlAgreementMutants|TestSharedRuneMutation)$/(wrong_rune_decoder|386|amd64)$'
```

The rune tests exercise two independent checks. Replacing only the executable decoder breaks agreement. Replacing the shared decoder preserves agreement but both Lean definitions disagree with Go on a malformed byte.
