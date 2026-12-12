# Quint + Go Research Prototypes

This directory isolates Stage 0 fixtures and four targeted prototypes evaluating how to generalize Vergo with Quint for concurrent (and later distributed) Go software alongside Lean proofs.

See [plan.md](plan.md) for the corpus (`C1`–`C3`), seeded mutants, and track briefs (`Q-A` through `Q-D`), [findings.md](findings.md) for the synthesized results (including Track Q-E), and [ux-proposal.md](ux-proposal.md) for the proposed combined Lean + Quint developer/agent UX.

## Setup & Preflight

```sh
cd research/quint
npm install --no-audit --no-fund
./preflight.sh
```

`preflight.sh` verifies Go, Lean, Quint (Rust backend), Apalache (using Java 21 when present), and the baseline fixture tests.
