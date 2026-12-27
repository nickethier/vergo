# Notes for agents working on Vergo

## Where documentation goes

- `docs/roadmap.md` is the current status page. When you open, merge or close work tracked by an issue, update its **Current work** section in the same PR. When a numbered track finishes, move it into the **Completed milestones** table and link its report. Milestones from 45 on are listed from the titles of their reports, so they need no edit there.
- `docs/roadmap-history.md` is the archived plan for Milestones 1–44 as of 2026-12-16. Do not edit it except to fix links.
- `docs/milestones/` holds one plan or report per milestone: `milestone-N.md`, `milestone-N-results.md`, or `milestone-N-<target>.md` when a milestone has several targets. New milestone reports go here, not in `docs/`.
- `docs/` itself holds topic guides and cross-cutting reports that stay current, such as `quint-testing.md`, `native-conformance.md`, `consolidation.md`, `semantic-cleanup.md` and `stdlib-coverage.md`. Update the guide in place instead of adding a dated copy.
- `skills/vergo/` is the skill that `vergo setup` writes into other projects. Update it when a command, a result or the way to use Vergo changes. Tests check its examples, links and command names.
- Use relative links. From `docs/milestones/`, the repository root is `../../` and the other docs are `../`. Before opening a PR that moves or adds docs, check that every relative Markdown link in the files you touched still resolves.

## Keep pull requests independent

Several pull requests are open at once. Each one should merge without touching lines that the others touch.

- Leave the generated pages alone: `docs/module-coverage.md`, `docs/rule-coverage.md`, `docs/language-coverage.md` and `docs/milestones/README.md`. CI refreshes them on main after each merge. If a merge conflicts there, take main's version.
- Do not quote totals of the benchmarks, such as "1,010 of 5,476 functions", in a milestone report. They depend on what merged first. Say what the change adds, such as the rules it proves.
- Start a milestone report with `# Milestone N — Title`. The list of milestones is made from these titles.
- Put new example code for the rules benchmark in its own files in `testdata/rules/shop`, not at the end of `shop.go`. Keep `testdata/rules/rules.yaml` sorted by rule name.
- Give each conformance suite its own file in `testdata/conformance/inventory`.

## Branches

Work happens on short-lived branches named for their issue or track, such as `feature/mNN-*`, `semantics/NN-*`, `conformance/NNN` or `feature/quint-phase3-*`. PRs are squash-merged, so a merged branch is never an ancestor of main. Delete the branch once its PR merges or closes.
