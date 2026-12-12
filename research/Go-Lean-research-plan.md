# Go to Lean — design and research plan

Draft 0.1 · Decision document and experiment briefs · No experimental results yet

## 1. The decision we need to make

Can we take an ordinary Go function, give an agent an independently specified property, and check a proof tied to that exact implementation at a cost that makes sense on every change?

Start with a capacity check and finish with a two-pool migration. The first exposes the difference between machine and mathematical arithmetic. The second tests whether verified decisions compose into an invariant over a sequence of operations. Between them, binary search tests whether the representation helps agents prove something genuinely inductive.

**Recommended starting bet.** Use a typed Go frontend, preserve a small executable representation of the original control flow, and let agents work with simpler Lean equations when we can justify those equations. Challenge every layer against a cheaper baseline. A new IR, a compiler fork, a general heap, and a proof orchestration service all need evidence before we build them.

**Success for the research cycle.** Produce one replayable chain from Go source to a kernel-checked property, one concrete defect reproduced in Go, and a table showing exactly which links are tested, proved, or assumed. If a link fails, isolate the smallest failing example and use it to scope the first release. A translator demo alone does not answer the question.

## 2. Candidate design

| Boundary | Proposed output | Decision owner |
|---|---|---|
| Build selection | Package closure, source digests, build tags, Go version, GOOS/GOARCH, word size | B |
| Extraction | Typed functions, basic blocks, edge arguments, operation types and source spans | A, B |
| Execution | Small-step semantics over block, locals and optionally heap, with explicit return and panic | C, E |
| Proof interface | Direct execution lemmas or recursive Lean equations with a checked correspondence theorem | C, D |
| Contract | Reviewed precondition, postcondition, permitted effects and termination requirement | Coordinator, F |
| Evidence | Theorem name and type, transitive axioms, tool and input hashes, replay command | F, G |

Keep these as artifact boundaries for experiments. A file and a command suffice. The coordinator owns frozen contracts and mutants. Agents may propose revisions separately. Any accepted revision gets a new ID and a fresh baseline.

### What the proof should say

For a deterministic entry point and every well-formed starting state satisfying its contract, execution reaches a normal return in finitely many steps, the returned value and observable state satisfy the postcondition, and protected locations are unchanged. For a function allowed to panic, specify which inputs panic and which state is visible at that point. Prove determinism or account for every possible execution before relying on an existential run.

For a functional model F and extracted program P, split the work into two claims.

1. **Correspondence.** From related inputs, execution of P agrees with F on outcomes and observable state. For loops, show progress and termination on the contracted domain, or explicitly label the result partial.
2. **Refinement.** F satisfies the independent mathematical contract. Compose the claims and report any preconditions still owed by callers.

A direct proof about P can skip F. An interpreter exhausting fuel reports unknown. It cannot establish divergence or discharge a theorem. Differential tests increase confidence in extraction. They do not establish source equivalence. Even after successful translation validation, Go build selection, the frontend, the semantic definitions, the contract and the Lean checking environment remain trust boundaries. No claim about emitted machine code.

### Scope for the first cycle

Sequential, deterministic Go, fixed-width unsigned integers, booleans, target-sized indices, structs, direct calls and selected slice operations. Start on linux/amd64. Record architecture explicitly. Restrict the slice model to valid descriptors with lengths representable as Go int and stable backing storage during read-only calls. Exclude resource exhaustion. Reject unmodeled constructs at their source spans, including reachable unsupported callees. No implicit axioms for external calls. Concurrency, unsafe, reflection, cgo, floating point, recovery and arbitrary interfaces are out of scope. Pointers and append are probes for the boundary of support.

## 3. Shared corpus and controls

The companion kit includes Go source and smoke tests. These are proposed inputs awaiting execution. If working from this document alone, use the following contracts as the canonical cases. M denotes 2^64 − 1. Arithmetic in specifications is mathematical unless a modulus is explicit.

| ID | Go entry | Required observation | Negative or boundary control |
|---|---|---|---|
| K1 | Fits(c,u,r), FitsRewrite | True iff u+r ≤ c over naturals, for all uint64 inputs | FitsWrap adds before comparing. At (100,90,M) it accepts incorrectly. Also test exact fit and u > c |
| K2 | Quot(n,d) | Floor quotient for d > 0, otherwise division panic | Suppress the panic in the model and require detection at (1,0) |
| K3 | Sum8(n) | Sum of [0,n) modulo 256 with termination | Drop the last add. Exhaust all 256 inputs, including 24 → 20 |
| K4 | LowerBound(xs,key) | For sorted input, 0 ≤ i ≤ len, every earlier value < key, every later value including i ≥ key. Prove safe termination | Replace < with ≤ on [1,3,3,9], key 3. Separately remove +1 for a progress failure on [1], key 2 |
| K5 | Twice(xs) | Non-nil fresh result, same length, doubled modulo 2^64, input unchanged, no writable overlap | Reuse input as output. Include nil, empty and M |
| K6 | Touch(a,b) | On non-nil inputs increment a modulo 2^64 then read b. Preserve all other cells | Equal initial values 10 yield 11 for shared address and 10 for distinct addresses |
| K7 | AppendRead(a,b) | Observe b after discarded append of 9 to a | From fresh [1,2] use a=v[:1:capA], b=v[1:]. capA=1 yields 2, capA=2 yields 9 |
| K8 | Move(p,n) | Accept iff n ≤ A and B+n ≤ M. On success transfer exactly n. On rejection return the original pool | Drop destination guard at (1,M), n=1. Also try always rejecting, which preserves totals |

A no-op migration preserves the total. This is why K8 requires exact acceptance and transfer as well as conservation. For K4, isolate safety and progress from sortedness so the agent can see which proof actually needs that hypothesis. For K5, test non-aliasing by writing to the result after return. Empty results need no distinct address claim.

## 4. Execution order

| Stage | Parallel assignments | Exit condition |
|---|---|---|
| 0 · Freeze | Coordinator runs preflight, pins versions, records fixtures and contracts | Shared manifest, native witnesses, Lean smoke proof |
| 1 · Explore | A reuse, B extraction, C semantics, D loops, E aliasing, F proof workflow | Six independent evidence packets, including blocked items |
| 2 · Integrate | G vertical slice with chosen components, independent replay by a different reviewer | Clean regeneration and checked results or minimized break |
| 3 · Decide | Coordinator reconciles reports and writes architecture decisions and implementation backlog | Every adopted component has evidence, an owner and a regression case |

Wave 1 can start together. C, D and F may use handwritten representations of the frozen fixtures. Label those results as model-only. No agent should wait for B or silently count a hand translation as extracted code. G must replace handoffs with generated artifacts before claiming integration.

### Stage 0 protocol

- Verify the actual Go distribution with `go version`, then record `go env GOOS GOARCH GOVERSION`, `lean --version`, `lake --version`, dependency revisions and host resources. Pin one Lean toolchain and library set. Run a tiny theorem and print its axioms.
- From fixtures run `go test -count=1 ./...`. Record the original source hashes before formatting or mutation. Keep seeded defects in isolated copies. The test harness itself is outside the extraction scope.
- Freeze the exact Lean proposition types for scored tasks after checking the prose contracts. Keep intended semantics separate from generated definitions. Publish a dependency allowlist and agent budget before comparing variants.
- If a tool is unavailable, report the failed command and continue with independent source analysis. Do not score unexecuted experiments as failures or successes.

## 5. Prototype briefs

### A — Reuse audit and baseline

**Question.** Can an existing tool supply the extraction or proof interface cheaply enough to change the project?

**Build.** Pin go2lean and leanfran-go revisions. Attempt K1, K3, K4 and K7 unchanged first, then with the minimum documented annotations. Trace one operation from Go source through generated terms to the checked proposition. Inspect license, extension points, external dependencies, semantics for unsupported constructs, and the maintenance cost of carrying patches. Compare Aeneas and Goose on one analogous loop or mutation at the design level.

**Measure.** Per case, distinguish rejected, extracted, executable, bounded search, model theorem and checked correspondence. Record source edits, assumptions, setup time, patch size and one generated example. Verify that the theorem mentions the generated implementation.

**Decision.** Reuse a component if it preserves the required observations and allows independent contracts and reproducible replay. Prefer an adapter when only the interface differs. Recommend replacement only with a concrete semantic or maintenance blocker. Expected learning is which parts already exist and where our contribution would begin.

### B — Choose the Go extraction boundary

**Question.** Which frontend retains enough high-level structure while making evaluation order explicit?

**Build.** Compare typed AST via go/packages and go/types with x/tools/go/ssa for K1–K8. Emit normalized dumps for K1, K3 and K4. For K1 and K7 inspect compiler IR or SSA diagnostics on the pinned toolchain and identify what a native hook would recover. A dump is a comparison artifact, never a production parser. Include a short-circuit division guard and a parallel assignment swapping two loop variables.

**Measure.** Count implicit checks requiring reconstruction, lost source spans, control-flow nodes, synthetic operations, unsupported instructions and unstable IDs across repeat builds. Trace int width on amd64 and 386 via target type sizes. Show whether edge arguments preserve simultaneous phi updates.

**Decision.** Prefer public SSA when it captures execution order and typed AST metadata fills the gaps. Keep structured AST lowering if reconstructing simple loops materially increases proof burden in D. Require a specific irrecoverable semantic gap before approving a compiler fork. Deliver a minimal serialized function and a rejected-feature diagnostic.

### C — Semantics and translation validation

**Question.** How much trust can we remove for straight-line and branching code at reasonable proof cost?

**Build.** Implement just enough Lean syntax and execution rules for K1 and K2, then one K3 back edge. Compare direct proofs over an interpreter with equations plus a simulation lemma. Model unsigned wrap, branch selection, argument passing and division panic. Define how a successful execution relates to its input and output. Inject a reversed branch, wrong width and suppressed panic independently into the simplified representation while holding the deep program fixed.

**Measure.** Separate reusable lemmas from per-function proof lines, kernel replay time, number of residual assumptions and first failing transformation. Replay concrete disagreements. Change both representations in the same way once to demonstrate the blind spot that only an independent oracle catches.

**Decision.** Adopt dual representations if the correspondence proof can be generated from reusable rules and makes D or F easier. If direct interpretation wins, postpone functionalization. If only a shallow model succeeds, label the initial product model-level verification. Deliver the exact statements, proof dependencies and trust diagram.

### D — Loop reconstruction versus direct invariants

**Question.** Do structured recursive functions reduce effort relative to proving a control-flow invariant directly?

**Build.** Give both approaches the same K3 and K4 contracts. For recursion, derive state parameters from edge arguments and a decreasing measure. For direct proofs, attach invariants to the loop header and prove initiation, preservation, exit and progress. For K4 try the interval [lo,hi), prefix/suffix partition, and measure hi−lo. Derive midpoint safety under target-width arithmetic. Run both mutants.

**Measure.** Record proof obligations by kind, arithmetic bridge lemmas, required hints, manual edits, elapsed time, and replay cost. Re-run after renaming locals and rewriting a loop without changing behavior. State precisely how termination was established.

**Decision.** Select the simpler interface that proves total K4 and survives refactors. If neither closes K4, report the first unresolved goal and isolate whether it is a missing word lemma, inadequate invariant, extraction defect or search failure. Keep K3 as the initial loop milestone.

### E — When may mutation become a value transformation?

**Question.** How often can we prove a useful local isolation condition without a general Go heap?

**Build.** Compare a conservative freshness and escape rule for K5 with a tiny reference heap for K6 and K7. Represent allocation identity, offset, length and capacity. Model the observable effect of append with and without spare capacity. Add a helper that leaks a reference and a case with disjoint views of the same allocation. Require the fast path to explain its justification or refuse the transformation.

**Measure.** Report a case matrix of safe lifts, correctly rejected lifts, unnecessary rejections and unsound acceptances. Compare return values and caller-visible memory. Where practical, enumerate valid subviews of backing arrays of length zero through four, including nil separately. State the limits of the enumeration.

**Decision.** One unsound acceptance disqualifies that rule. A checked local freshness rule is sufficient for an isolated-buffer milestone. If the rule is only tested, expose it as trusted or keep mutation out. Choose explicit heap support only if target workloads require it. Deliver minimized alias witnesses and a proposed effect summary.

### F — Agent proof economics and specification quality

**Question.** Does the agent add measurable value beyond fixed tactics, and do proofs survive code changes?

**Build.** Use frozen K1, K3, K4 and K8 propositions. Compare a fixed tactic script, an agent with raw Lean diagnostics, and the same agent with named subgoals and a shared lemma catalog. Use identical models and theorem statements across treatments. Start fresh sessions with three trials per agent arm per task, capped at 15 minutes and 20 Lean checks per trial. Report actual token use and any human hints. These are pilot budgets, not performance targets.

**Controls.** Challenge an always-rejecting migration, an impossible precondition and a theorem about an unused model. Test a harmless Fits rewrite and a behavior change. Reject altered proposition types, unapproved axioms, placeholders and edits outside proof files. Rebuild from a clean trusted project with a fixed import set. Inspect transitive axioms and verify the target declaration against the frozen type.

**Measure.** Per task report solved trials, median and range of time, model cost, proof replay time, repairs after edits and concrete defects found. A failed tactic is not a counterexample. Count a mutant as detected only with a witness or checked refutation. Keep inconclusive trials visible.

**Decision.** Build agent coordination only if decomposition improves completion or repair cost over raw diagnostics on the same tasks. Prefer deterministic tactics for routine arithmetic. Small samples guide the next experiment and cannot establish broad reliability. Deliver prompts, transcripts, patches and standalone replay commands.

### G — Integration and maintenance trial

**Question.** Does the chosen path still work when an actual Go edit invalidates a proof?

**Build.** Integrate K1, the strongest supported loop and K8 using the selected frontend and proof interface. Prove that folding Move over any finite sequence of requests preserves the initial mathematical total, using the single-step theorem for both acceptance and rejection. Include exact transfer in the single-step theorem. Record the Go-to-model link for the fold separately if the fold exists only in Lean.

**Replay.** From a clean checkout regenerate, check and fingerprint the evidence. Apply a comment edit, a semantics-preserving rewrite, a dependency behavior change, the overflow mutant, and a contract edit separately. Verify that stale artifacts cannot be reported as current. Independently reproduce a witness in native Go. Ask another reviewer to rerun the package without the author's local cache.

**Decision.** Ship a narrow pilot only for the cases whose full declared assurance level replays. If K8 is blocked, choose K1 plus K3 as the first implementation target and capture the missing capability. If even K1 cannot be tied to the source and replayed, stop runtime work and fix that boundary first.

## 6. How to collect the reports

Give each subagent the whole plan, the frozen manifest, its own brief and a private output directory. Use the following common instruction.

> Own only your assigned experiment. Build the smallest executable artifact that distinguishes the options. Preserve the shared inputs. State a prediction before running. Include command logs, raw results, a failing or discriminating example, competing explanations and a recommendation that names its reversal condition. Separate published claims, observed results and inference. Return partial evidence if blocked. Do not change the shared contracts to make a proof succeed.

Each packet contains report.md, a replay script, a manifest, raw measurements, and generated artifacts or exact regeneration steps. Keep inputs with secrets out of logs. Use one row per case, treatment and trial. No pooled score across different assurance levels.

| Field | Required content |
|---|---|
| Identity | Track, case, variant, trial, source and contract digests, dependency revisions |
| Execution | Exact command, environment, exit status, wall time, checker time, agent cost if applicable |
| Result | Rejected, mismatch, witnessed defect, tested, model proved, correspondence proved, unknown or blocked |
| Evidence | Artifact paths, theorem type, axioms, reproduction input and observations |
| Interpretation | Decision affected, confidence, alternative explanation, smallest next test |

## 7. Synthesis and implementation handoff

First reproduce the most consequential positive and negative result from each packet. Resolve conflicts using a common fixture and pinned manifest. An observed semantic discrepancy takes precedence over throughput. Treat any silent unsupported behavior, stale success, or false assurance claim as a release blocker for the affected path.

| Decision | Evidence | Default if unresolved |
|---|---|---|
| Reuse or build | A + B | Keep a replaceable frontend adapter |
| Public SSA or structured source | B + D | SSA with typed source metadata |
| Direct semantics or functionalization | C + D + F | Direct semantics for the supported subset |
| Mutation boundary | E + G | Reject unproved alias-sensitive transformations |
| Agent runtime | F + G | CLI, checked-in proof files and fixed tactics |
| First user-facing guarantee | C + G | State only the strongest successfully replayed claim |

The coordinator returns a short decision record for each row, a supported-feature matrix, an explicit trust statement, a list of rejected options and reopening triggers, and a dependency-ordered backlog. Each backlog item needs a fixture, a success condition and a negative control. Estimate effort after the prototypes expose the actual integration cost.

**Provisional build order.** (1) Reproducible extraction and native oracle for K1/K2. (2) Checked arithmetic contracts and a replay manifest. (3) K3 loop and K4 search. (4) K8 compositional verification and change tracking. (5) K5 only when E supports it. Advance K8 before K4 if the project benefits more from compositional decisions than general loops. Defer general heap and concurrency until a concrete target forces them.

## 8. Primary reading for the research teams

Use these as starting points. Record exact revisions and verify project claims against the code used in each experiment.

- [Go compiler overview](https://go.dev/src/cmd/compile/README) and [compiler SSA](https://go.dev/src/cmd/compile/internal/ssa/README)
- [Public Go SSA](https://pkg.go.dev/golang.org/x/tools/go/ssa) and [Go specification](https://go.dev/ref/spec)
- [Aeneas overview](https://github.com/AeneasVerif/aeneas/blob/main/documentation/aeneas-overview.md) and [Charon](https://github.com/AeneasVerif/charon)
- [Goose](https://github.com/goose-lang/goose) and [Perennial](https://github.com/mit-pdos/perennial)
- [go2lean packages](https://pkg.go.dev/github.com/fooexec/go2lean/internal) and [leanfran-go author walkthrough](https://s.conao3.com/blog/2026/3b66b5)
- [Lean language reference](https://lean-lang.org/doc/reference/latest/)
