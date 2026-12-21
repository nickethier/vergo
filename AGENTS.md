# Notes for agents working on Vergo

## Where documentation goes

- `docs/roadmap.md` is the current status page. When you open, merge or close work tracked by an issue, update its **Current work** section in the same PR. When a milestone or numbered track finishes, move it into the **Completed milestones** table and link its report.
- `docs/roadmap-history.md` is the archived plan for Milestones 1–44 as of 2026-12-16. Do not edit it except to fix links.
- `docs/milestones/` holds one plan or report per milestone: `milestone-N.md`, `milestone-N-results.md`, or `milestone-N-<target>.md` when a milestone has several targets. New milestone reports go here, not in `docs/`.
- `docs/` itself holds topic guides and cross-cutting reports that stay current, such as `quint-testing.md`, `native-conformance.md`, `consolidation.md`, `semantic-cleanup.md` and `stdlib-coverage.md`. Update the guide in place instead of adding a dated copy.
- Use relative links. From `docs/milestones/`, the repository root is `../../` and the other docs are `../`. Before opening a PR that moves or adds docs, check that every relative Markdown link in the files you touched still resolves.

## Branches

Work happens on short-lived branches named for their issue or track, such as `feature/mNN-*`, `semantics/NN-*`, `conformance/NNN` or `feature/quint-phase3-*`. PRs are squash-merged, so a merged branch is never an ancestor of main. Delete the branch once its PR merges or closes.
