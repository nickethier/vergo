# Proposed UX: Layered Go Verification With Lean and Quint

Draft 0.1 · Design proposal grounded in [findings.md](findings.md) (Tracks Q-A through Q-E)

## Design Principle

Keep **production Go code unmodified**, treat **Lean and Quint as complementary layers**, and integrate conformance directly into ordinary **`go test -race ./...`** while **`vergo`** orchestrates proof checking, model checking, anti-vacuity gates, and unified provenance.

- **Agents** author/repair Go code, Lean proofs, Quint models, and thin Go conformance drivers.
- **Human reviewers** audit four small, high-leverage surfaces: Lean contracts, Quint invariants/observations/domain bounds, Go `Snapshot()` projections, and the final claim-scoped evidence packet.

---

## 1. Repository Layout

Verification artifacts live beside the Go package they cover; conformance harnesses are standard Go test files:

```text
internal/ledger/
├── move.go                  # Pure kernel: Move(Pool, uint64) (Pool, bool)
├── ledger.go                # Concurrent shell: Reserve / Commit / Abort
├── ledger_test.go           # Regular unit tests
├── ledger_mbt_test.go       # Forward MBT in testing/synctest (imports vergo/pkg/mbt)
├── ledger_trace_test.go     # Reverse trace validation under -race (imports vergo/pkg/trace)
└── verify/
    ├── Move.contract.lean   # Reviewer-owned Lean contract (unbounded uint64)
    ├── Move.proof.lean      # Agent-writable Lean proof
    ├── ledger.qnt           # Protocol spec + reviewer-owned invariants & observations
    └── regressions/         # Saved failing .itf.json counterexamples replayed in go test
        └── double_commit.itf.json
vergo.yaml                   # Reviewer-owned manifest tying layers and gates together
```

---

## 2. Manifest (`vergo.yaml`)

One reviewer-owned file declares the layers, bounds, anti-vacuity observations, and links between kernels, protocol models, and Go conformance tests:

```yaml
targets:
  - name: ledger-move-kernel
    engine: lean
    pkg: ./internal/ledger
    func: Move
    profile: move
    contract: internal/ledger/verify/Move.contract.lean
    proof: internal/ledger/verify/Move.proof.lean

  - name: ledger-protocol
    engine: quint
    spec: internal/ledger/verify/ledger.qnt
    module: ledger
    invariants: [conservation, reservedWithinA, commitOnce]
    observations:
      - committedTransfer
      - abortedReservation
      - idempotentRetry
      - fullUtilization
    sim: { samples: 2000, max_steps: 20 }
    bmc: { max_steps: 6 }

  - name: ledger-conformance
    engine: go-conformance
    pkg: ./internal/ledger
    tests: [TestLedgerMBT, TestLedgerLinearizability]
    links: [ledger-move-kernel, ledger-protocol]
```

---

## 3. CLI Surface

Existing Lean commands (`vergo extract|emit|obligations|validate|check|witness`) stay unchanged. Proposed additions:

| Command | Purpose | Typical latency |
|---|---|---|
| `vergo model sim` | Fast Tier-1 Quint loop: `quint typecheck` + Rust simulation + per-goal `--observation` anti-vacuity gate | ~1–2 s |
| `vergo model verify` | Tier-2 Apalache bounded symbolic check (requires Java 21) | ~5–15 s |
| `vergo replay --trace FILE --test NAME` | Deterministically replay one saved `.itf.json` counterexample through a Go MBT test | < 0.5 s |
| `vergo verify [target]` | Run all layers declared in `vergo.yaml`, check input stability, and emit one claim-scoped JSON evidence packet | seconds to tens of seconds |

---

## 4. Go Test Library UX

### A. Forward MBT Inside `testing/synctest` (`pkg/itf` + `pkg/mbt`)

Primary runner for state machines, timers/TTLs (`time.Now()`), channels, cancellation, and (later) in-process simulated networks:

```go
func TestLedgerMBT(t *testing.T) {
    mbt.Run(t, mbt.Config[LedgerView]{
        Spec:      "verify/ledger.qnt",
        Module:    "ledger",
        Traces:    200,      // ~50-100 ms total replay inside synctest
        MaxSteps:  30,
        Seed:      1,
        Synctest:  true,     // per-trace synctest.Test + synctest.Wait() after each step
        Observe:   []string{"poolA", "poolB", "reserved", "pending", "committed", "ok"},
        Require: map[string]mbt.CoverageGate{
            "commitSucceeded": {MinTraces: 20, Pred: func(tr itf.Trace) bool { ... }},
        },
        RegressionsDir: "verify/regressions",
        NewDriver:      func() mbt.Driver[LedgerView] { return &ledgerDriver{} },
    })
}
```

The agent implements four small methods on `mbt.Driver[S]`:
- `Reset(ctx) error` — construct SUT (and virtual clock/network wiring if needed).
- `Step(ctx, action string, picks itf.Picks) error` — read typed parameters via accumulating `PickReader` (`String`, `Uint64`, `Int`, `Bool`, `Err()`) and invoke the real Go API.
- `Snapshot(ctx) (S, error)` — project observable SUT state into `S`.
- `Close() error` — release blocked goroutines/contexts so the `synctest` bubble exits cleanly even after a mutant divergence.

**Failure output** separates **driver errors** from **SUT mismatches** and prints sorted field-level diffs with exact trace, step, action, and picks:

```text
FAIL TestLedgerMBT (trace=3 step=7 action=commit picks={id:"r1"})
  pending.r1: unexpected 2 (want absent)
  reserved:   got 2, want 0
  replay:     vergo replay --trace /tmp/.../trace_3.itf.json --test TestLedgerMBT
```

**Built-in campaign coverage** computes action/outcome histograms and `Require` gate counts directly over the *replayed* ITF traces. A `200/200` clean run fails with `coverage_insufficient` if a required scenario was starved (avoiding the Track Q-E blind spot where `--observation` passed at 2,000 samples while the MBT campaign hit 0/50).

### B. Reverse Trace Validation (`pkg/trace`)

Complementary runner for real concurrent goroutine interleavings (such as non-blocking lock-gap races missed by serial/quiescent replay) and, later, live multi-process integration/chaos traces:

```go
func TestLedgerLinearizability(t *testing.T) {
    rec := trace.NewRecorder()
    l := New(5, 0)

    rec.Concurrently(func(g trace.Go) {
        g.Do("Reserve", id, n, func() any { return l.Reserve(id, n) })
    }, ...)

    trace.Validate(t, rec, trace.Config{
        Spec:     "verify/ledger.qnt",
        Module:   "ledger_trace",
        Watchdog: 500 * time.Millisecond, // turns hanging calls into unaccepted "pending" events
    })
}
```

Internally, `pkg/trace` applies Track Q-B's proven safeguards:
- Stamps `[invoke, return]` outside each call (widening only — no false alarms from stamping).
- Supports `Begin()`/`End(events...)` for multi-step calls like `CloseBegin`/`CloseDone`.
- Cuts traces at quiescent points into small Quint `pure val` segments (avoiding Quint 0.35's superlinear typecheck cliff).
- Reminds users to keep an uninstrumented `go test -race` target alongside recording, because recorder atomics add happens-before edges that can mask SUT data races.

---

## 5. Agent Workflow (Fast Inner Loop → Evidence Gate)

1. **Kernel change (Lean):** `vergo obligations ...` → edit proof → `vergo check ...` (~2 s) until `proved_unbounded`.
2. **Protocol / concurrency change (Quint + Go):**
   - `vergo model sim` (~1 s) → checks invariants and runs each `observation` individually (fail-closed on `(exit, status)`). A deadlocked or over-constrained spec fails as `vacuous_spec`.
   - `go test -race -run TestLedger ./internal/ledger` (~1–3 s) → replays saved regressions + 200–500 `synctest` MBT traces + concurrent trace validation; reports field diffs or `coverage_insufficient`.
   - Save any newly found failing trace into `verify/regressions/` as a permanent deterministic regression fixture.
3. **Pre-PR gate:** `vergo verify` runs Lean + Quint sim + Apalache BMC + Go conformance and emits one JSON evidence packet.

---

## 6. Unified Evidence Packet (Claim-Scoped, Never Collapsed)

Vergo never collapses Quint checks into `model_proved`. Every claim records its engine, honest tier, domain bounds, coverage/observations, and explicit trust boundary:

```json
{
  "version": 1,
  "target": "internal/ledger",
  "go_manifest_sha256": "...",
  "spec_sha256": {
    "internal/ledger/verify/Move.contract.lean": "...",
    "internal/ledger/verify/ledger.qnt": "..."
  },
  "claims": [
    {
      "id": "ledger-move-kernel",
      "engine": "lean 4.22.0",
      "tier": "proved_unbounded",
      "status": "ok",
      "scope": "Move(Pool, uint64) for all uint64 inputs"
    },
    {
      "id": "ledger-protocol",
      "engine": "quint 0.35.0 + apalache 0.62.4",
      "tier": "checked_bounded",
      "status": "ok",
      "domain": { "ids": 2, "balances": "0..5", "max_steps": 6 },
      "observations_reached": [
        "committedTransfer",
        "abortedReservation",
        "idempotentRetry",
        "fullUtilization"
      ]
    },
    {
      "id": "ledger-conformance/mbt",
      "engine": "go-mbt (synctest)",
      "tier": "conformance_passed",
      "status": "ok",
      "traces": 200,
      "max_steps": 30,
      "seed": 1,
      "coverage": { "commitSucceeded": 142 }
    },
    {
      "id": "ledger-conformance/trace",
      "engine": "go-trace-val (-race)",
      "tier": "conformance_passed",
      "status": "ok",
      "ops": 484,
      "segments": 32
    }
  ],
  "trust_boundary": [
    "Lean proof covers Move() only; concurrent shell correspondence to ledger.qnt is tested, not proved.",
    "Quint invariants checked exhaustively only within the stated finite domain and max_steps."
  ]
}
```

---

## 7. Human Reviewer Checklist

On any PR with agent-authored proofs, specs, or drivers, a reviewer audits four small files instead of tactic or harness boilerplate:

1. **Lean contract** (`*.contract.lean`) — correct mathematical property and domain.
2. **Quint invariants, `observations`, and domain bounds** (`*.qnt` / `vergo.yaml`) — right safety/liveness properties, non-trivial reachability goals, boundary values included.
3. **Go `Snapshot()` projection** (typically 10–20 lines) — faithful view of real SUT state, no dropped or faked fields.
4. **Evidence packet** — no downgraded tiers, no dropped observations, no shrunk domains, no unreviewed trust-boundary changes.

---

## 8. Scaling Path to Distributed Networked Go

The same UX extends from single-process concurrent Go to multi-node distributed protocols without changing the workflow:

- **Layer 1 (Lean):** proves local pure node kernels (`Move`, ballot/quorum math, log-index invariants).
- **Layer 2 (Quint):** imports reusable fault-model building blocks from Vergo's Quint library (lossy/reordering/partitionable links, crash-recovery with durable vs. volatile storage, bounded clock skew, leader-lease/outbox/2PC templates).
- **Layer 3 (Go conformance):**
  - **In-process deterministic simulation (`pkg/mbt` + virtual network inside `testing/synctest`):** `Driver` runs N real Go service instances over an in-memory packet/RPC router; Quint drives `ClientRequest`, `Deliver`, `Drop`, `Partition`, `Crash`, `Restart`, and `Tick` across hundreds of multi-node traces in milliseconds.
  - **Real networked chaos/integration (`pkg/trace`):** the same Quint spec validates structured RPC/state traces emitted by multi-process or container test runs.

---

## 9. Open UX Choices to Confirm Before Phase 1

1. **Package-first vs. CLI-first entry:** Ship `pkg/itf` + `pkg/mbt` + `pkg/trace` as standalone Go test libraries first (usable immediately via `go test`), then layer `vergo.yaml` and `vergo model`/`vergo verify` orchestration on top—or build the CLI manifest alongside Phase 1?
2. **Quint toolchain management:** Expect `quint` on `PATH` (like `lean` today), or support project-local pinned `node_modules/.bin/quint` resolution in `internal/quint`?
3. **Conformance linking to Lean:** Should `vergo.yaml` enforce that any `go-conformance` target referencing a Lean kernel target fails if the Lean proof is stale or missing?
