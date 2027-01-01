# Working on Vergo

This file is for agents changing the Vergo repository. Agents using Vergo in another project should use [skills/vergo/SKILL.md](skills/vergo/SKILL.md).

## Read in this order

1. [README.md](README.md) for the project overview.
2. [docs/guarantees.md](docs/guarantees.md) for what each result means, trusted assumptions and limits.
3. The user guide for the feature you are changing, listed in [docs/README.md](docs/README.md).
4. For compiler or CLI changes, [docs/architecture.md](docs/architecture.md) and [docs/contributor/contributing.md](docs/contributor/contributing.md).
5. [docs/testing-and-ci.md](docs/testing-and-ci.md) before running tests or opening a PR. No CI checks a pull request, so [you run the tests that fit the change and record them](docs/testing-and-ci.md#before-you-merge).

## What is authoritative

- Current `docs/` topic pages describe current behavior. [docs/language-coverage.md](docs/language-coverage.md) is generated and is the reference for supported Go.
- Only [docs/roadmap.md](docs/roadmap.md) describes planned and active work.
- [docs/design/](docs/design/logical-verification.md) describes proposed work that is not the production path.
- Ignore `docs/history/`, `docs/releases/` and `research/` unless explicitly asked about history.
- If documentation disagrees with code, check the code and tests and fix the documentation in the same PR.

## Changing Vergo

- Write idiomatic Go. Reuse existing compiler and checking logic instead of adding a parallel implementation.
- Never weaken a rule, contract or audit, add an axiom, or use `sorry` or `native_decide` to make a check pass. Do not remove regression tests.
- When behavior changes, update the existing topic page and `skills/vergo/` in the same PR. Do not add milestone plans or dated reports.
- Leave generated coverage pages alone. CI refreshes them on main.
- Check relative links and anchors after moving documentation. Run `python3 scripts/check-docs.py`.

## Merging

- CI does not run on pull requests. Never wait for it. Merge when the pull request has a complete [Verification section](docs/testing-and-ci.md#before-you-merge).
- Record only what you ran, with its real result. Name what you did not run.
- CI runs on main after the merge. Each failure opens an issue with the label `main-failure`. [Pick up open ones](docs/testing-and-ci.md#failures-on-main) before new work.
