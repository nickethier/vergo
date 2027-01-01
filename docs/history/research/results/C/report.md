# C · Semantics and translation validation
Historical, not current behavior.

**Use direct interpretation for scalar contracts.** In this pilot a second representation made the K1 proof four times longer by source lines while keeping the same axiom set. The reusable branch rule worked. Reopen the choice if generated simulation certificates meaningfully reduce the cost of proving or maintaining loops.

## Hypothesis and setup

The working prediction was that arithmetic and short-circuit branches are simple enough for unfolding the interpreter, with simulation mainly useful once proof search needs separate equations. I wrote both models by hand, with the same contract, before comparing them. This tests representation costs only. No extraction or certificate generator was used.

From this directory run `sh replay.sh --time` with Go 1.26.12, Lean 4.22.0, sha256sum and Python 3 on PATH. Omit `--time` to skip the comparison and Python dependency. The Go probe runs inside the original fixtures module. Inputs, tool versions, witness outputs and all theorem dependency reports are in [replay.log](../../../../../research/results/C/replay.log). [results.csv](../../../../../research/results/C/results.csv) contains the comparison trials. The executable files are [Contract.lean](../../../../../research/results/C/Contract.lean), [Semantics.lean](../../../../../research/results/C/Semantics.lean), [oracle.go](../../../../../research/results/C/oracle.go) and [timings.py](../../../../../research/results/C/timings.py).

## Observations

| Result | Checked statement or observation |
|---|---|
| K1 direct | For every triple of 64-bit words, execution returns a Boolean. That Boolean is true iff the natural sum of used and requested is at most capacity. |
| K1 via equations | The interpreted result equals the shallow equation on all inputs, including the branch skipped when used exceeds capacity. The equation satisfies the same iff contract. |
| K2 | For every pair and any padding argument, the result equals the specification including divide-by-zero. The proof is definitional equality because both spell out the same test and Nat division. This makes it weak independent evidence about the language definition. |
| K3 one step | For i < n the back edge passes i+1 and s+i simultaneously. At (24,23,253) it passes (24,20). This is one UInt8 transition only. It does not establish loop termination, reachability or full correctness. |

The K1 statements appear as `fits_terminates`, `fits_direct`, `fits_sim`, `fits_math` and `fits_composed`. Both direct and composed proofs use propext, Classical.choice and Quot.sound. The correspondence step alone uses propext. K2 uses no axioms. There were no extra assumptions or placeholders. The core interpreter reduces structurally over finite expressions and branch trees. It has no heap, variable assignment or cycles. The K3 transition is a separate function.

| K1 approach | Per-function nonblank theorem lines | Six Lean invocations, median and range |
|---|---:|---:|
| Direct | 4 | 360.5 ms (306–529) |
| Simulation, math, composition | 16 | 325.5 ms (318–351) |

Both import the same precompiled definitions, including a common Boolean-termination lemma. The branch rule costs 10 reusable lines. Counts include theorem statements, exclude definitions and shared proofs. The comparisons alternate order. Times include process startup, imports, elaboration and kernel checking. Kernel-only time was not isolated. Overlap and machine noise preclude a speed claim.

## Controls and observed failures

| Injection | Input | Native Go | Faulty model |
|---|---|---|---|
| Swapped branch destinations | Fits(1,1,0) | true | false |
| Narrow input words to 8 bits | Fits(256,0,1) | true | false |
| Suppress division panic | Quot(1,0) | panic | number 0 |
| Use wrapping sum in both representations | Fits(100,90,2^64−1) | false | true |

For the first three, Lean checked explicit inequalities while the original deep program stayed fixed. For the fourth, Lean proved agreement of both wrong representations for **all** inputs by reflexivity. A separate checked witness refutes the arithmetic property, and the Go probe reproduces the discrepancy using Fits and FitsWrap. Once a wrong program is selected, translation validation alone cannot detect that choice.

## Trust boundary and next experiment

```mermaid
flowchart TD
  G[Go fixture] -->|sampled| W[Native observations]
  G -->|manual transcription| I[Lean IR]
  I -->|checked direct theorem| P[Contract]
  I -->|checked correspondence| S[Equation]
  S -->|checked refinement| P
```

The source-to-IR step and operation definitions remain trusted. This probe compares expected witness values independently in both languages. It does not establish a theorem connecting Go to Lean. The next task is to generate the K1 term from the typed frontend and recheck the unchanged direct proposition after selecting FitsWrap deliberately. Keep interval and width checks independent of the generated body. Require a native mismatch or checked refutation even when a proof search fails.
