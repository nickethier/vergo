# Contributing to Vergo

This page is for people changing Vergo. Users of Vergo in another project should start with [the documentation index](../README.md).

## Before you change code

1. Read [what a result means](../guarantees.md).
2. Read the user guide for the feature you are changing.
3. Read [testing and CI](../testing-and-ci.md) before you run tests or open a pull request.

## Review rules

- Write idiomatic Go. Reuse existing compiler and checking logic.
- Never weaken a rule, contract or audit, add an axiom, or use `sorry` or `native_decide` to make a check pass.
- Do not remove regression tests.
- When behavior changes, update the existing topic page and `skills/vergo/` in the same pull request.
- Do not add milestone plans or dated reports. Put current behavior on the topic page.
- Leave generated coverage pages alone. CI refreshes them on main.
- Check relative links and anchors after you move documentation. Run `python3 scripts/check-docs.py`.

## Evidence

A change that affects proofs or translation needs:

1. The program identity: source, toolchain, IR, contract and proof.
2. Separate reports for translation agreement and algorithm correctness.
3. A native comparison on boundary inputs, and a mutation that the original contract rejects.
4. A replay from a clean tree with `sh scripts/verify.sh` when Lean is required.

CI does not run on pull requests. Run the tests that fit the change, and record them in the [Verification section](../testing-and-ci.md#before-you-merge) of the pull request.

Give each independent change its own pull request. Several pull requests are open at once. Each one should merge without touching lines that the others touch.

## Parallel pull requests

- Keep `testdata/rules/rules.yaml` sorted by rule name.
- Put new rules-benchmark examples in their own files under `testdata/rules/shop`.
- Give each conformance suite its own file in `testdata/conformance/inventory`.
- If a merge conflicts on a generated coverage page, take main's version.

## Toolchains

Users need Go 1.26 or newer. Contributors pin the releases in [testing and CI](../testing-and-ci.md#supported-go-releases). Lean 4.22.0 is the prover version. Quint 0.35.0 is the model checker version.

## Frozen models

CI on main re-emits the frozen M6 standard-library models and compares them with `research/m6/models.sha256`. That file pins 64 digests: 42 entry points on linux/386 and on linux/amd64. Compare them yourself before you merge a change to the emitted Lean. Follow [the M6 steps](../../research/m6/README.md) before you change a digest. The M3 pilot replay is in [research/m3](../../research/m3/).
