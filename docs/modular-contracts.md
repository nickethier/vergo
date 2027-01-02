# Modular contracts

MC0 ([#423](https://github.com/nickethier/vergo/issues/423)) defines the
[frontend records](../internal/modcontract/model.go), target resolution and
[quota fixtures](../internal/modcontract/fixtures_test.go) for
[discussion #384](https://github.com/nickethier/vergo/discussions/384).
MC1 adds the [marker package](../pkg/contract/contract.go) and experimental
[external discovery](../internal/modcontract/external.go). There is no change
to production verification. The markers do no runtime checking. Import
`github.com/nickethier/vergo/pkg/contract` in a test file only for this form.
It belongs to the small `pkg` module, so a project that writes contracts does
not require the vergo command.

Use Load to resolve the selected caller packages and load their module
dependencies with tests. External with LowerPredicate checks clauses on
bool, uint8 and uint64 values. The expression subset includes comparisons,
addition, subtraction, logical operators and direct parameter references.
Both operands must be pure and total. Unsupported target types can resolve
by identity yet fail predicate lowering. Build constraints select which
declarations exist. Loading fails for broken selected builds, including
a visible declaration whose target is excluded.

## Which function owns a contract?

In a test file, put the context first, then the input parameters and finally
the return values. These are alternative declarations for the same target.

```go
func ContractRemaining(c contract.C, limit, used, result uint64) {
    c.Requires(used <= limit)
    c.Ensures(result == limit-used)
}

func ContractQuotaBalance(c contract.C, limit, used, result uint64) {
    c.For(quota.Remaining)
    c.Requires(used <= limit)
    c.Ensures(result == limit-used)
}
```

The first belongs in package quota. The second can live in a package
importing quota. The suffix is a description when a target is supplied.

1. MC1 finds package functions beginning with Contract and taking the exact
   marker context. Leave unrelated helpers and Rule selection alone. Use
   ContractF for F, without a separator. Bare Contract requires an explicit target.
2. Recognize a single leading c.For by method and parameter identity. Pass
   the resolved function to [Resolve](../internal/modcontract/bind.go).
   Explicit selection wins even if QuotaBalance exists. An invalid, repeated,
   late or unresolved selection is an error before lookup. Never pass nil
   for an attempted binding. Only omission enables exact package-scope
   suffix lookup, including unexported names in the same package.
3. Accept statically identified functions irrespective of naming or package.
   Resolve imported names by object identity and method expressions such as
   (*Account).Withdraw with the receiver in first input position. Bind the
   declared method directly. Reject implicit receiver adjustments until
   modeled. Require concrete instances for generic signatures and preserve
   type arguments. A variadic parameter occupies one slice slot. Reject
   dynamic values and bound receivers without a unique modeled target.
4. Match positions with types.Identical in a shared type universe. Names
   may differ and production results may be unnamed. Reconcile test variants
   with the production package before indexing. No target may acquire two
   owners, including via an import alias, another package or inline clauses.
   A resolved name alone supplies no evidence about an external dependency.
   Keep unavailable bodies and unsupported signatures visible as gaps.

## Inline declarations

MC2 binds [inline clauses](../internal/modcontract/inline.go) to their enclosing function.
For example, a production function may have this form.

```go
func Remaining(limit, used uint64) (result uint64) {
    if contract.Spec {
        var c contract.C
        c.Requires(used <= limit)
        c.Ensures(result == limit-used)
    }
    return limit - used
}
```

Use one form per target. The block must come first and all results must
be named. The [compiler experiment](../internal/modcontract/testdata/compiler/README.md)
found unchanged ordinary code generation and changed coverage instrumentation
for the measured functions and callers on Go 1.26.12 and 1.27.5.

Use a constant-false
guard and a zero-sized context. Reject c.For there. Reuse MC1 validation
before SSA construction. Reject mutation, go, defer, branches, aliases of
markers, context escape and unsupported calls. Preserve source positions.
Check both callee and caller code generation against unannotated builds.

## Shared handoff

- MC1 and MC2 lower to ordered, labeled clauses. Requires sees entry inputs
  only. Ensures sees entry inputs and final results. Check arity, purity,
  totality and sorts before Collect. Collect rejects malformed records,
  duplicate owners and cycles in supplied specification dependencies.
  Missing groups mean true. Require at least one clause. Report domain
  viability as witnessed, empty or unknown independently of proof success.
- MC3 builds an inventory under an independently selected package set,
  platform, tags and test scope. Load contract declarations even when test
  callers are excluded. Identify a source call by build, caller, position
  and zero-based lexical ordinal. Keep its callee and path for each lowered
  occurrence. Ordinal does not specify execution order. Reconcile by source
  and local Expr.Site with Node.Checks. Surface unsupported calls, unresolved
  dispatch and external boundaries. An inventory with gaps cannot certify
  complete coverage.
- MC4 and MC5 extend [L2](design/logical-verification.md#l2-generation). Start with pure,
  total, acyclic single-result Bool, BV8 and BV64 programs. Generate predicate
  safety, implementation and caller roots. Require normal completion on the
  domain even for Requires alone. Reject unsupported paths and resource
  exhaustion. For every reached call after argument evaluation, prove each
  requirement under the caller domain and current path, even on executions
  that later panic. No caller declaration means an unrestricted entry.
- MC6 may use a summary only with a checked instantiation of the implementation
  theorem and the site proofs. Retain separate occurrences of shared IDs.
  Use logic.NewClosure for dependency order and Plan.Validate for independent
  regeneration as L2 expands. A dependency grants no assumption. Require
  audited Lean evidence for the full closure under the [engine policy](design/logical-verification.md).
  Keep pilot output separate from production receipts.
- Follow the ruleRestrictions pattern in cmd/vergo/prove.go from #387 and
  #420. Derive disclosures from the ordered premises actually emitted.
  Never import retry restrictions or suggested safety conditions as declared
  preconditions. MC9 operation safety and MC10 advisory inference remain
  separate from the reviewed domain.

## Acceptance cases

Each of Remaining and Left needs a safety check for each clause and an
implementation root. Both take two BV64 inputs and return BV64. The
requirements are safe on all inputs and guarantees on valid returns.
Under the guard used <= limit, prove CanAllocate and the first Allocate
call. Use the checked result and requested <= remaining to establish
that the second addition fits and the next call is valid. Left relies
on its declared domain. Guarded must discharge that domain to use Left.

The fixture table pins nine caller occurrences with paths. Five require
proofs and four require native replay. Record the caller inputs, evaluated
arguments, failed clause and exact site. Available(0,1), Reversed(0,1)
and Discard(0,1) reach Remaining(0,1). Swapped(1,0) reaches the same bad
arguments. The native return alone cannot establish a discarded call.
MC5 must observe execution and reject dropped sites, wrong paths, stale
evidence and missing dependencies. Unconfirmed witnesses remain unresolved.

Run the fixture and declaration checks with
`go test ./internal/modcontract ./internal/modcontract/testdata/quota`.

## Caller coverage

[DiscoverCalls](../internal/modcontract/inventory.go) examines source and SSA in the selected caller packages, including functions without declarations. Exported targets have a boundary outside this scope. A test variant contributes additional callers only when requested. Passing or storing a target as a value is a gap, because code outside the selection can call it. Lexical paths explain diagnostics. They never provide assumptions for proofs.

[Reconcile](../internal/modcontract/reconcile.go) repeats discovery and maps physical call positions to ordered checks in freshly extracted scalar programs. It retains local site numbers and distinct expansion paths. The quota fixture has nine direct sites and a tenth occurrence through Guarded calling Left. Missing sites, unsupported signatures, changed selections and discovery gaps prevent a complete coverage result. This is a structural check. Verification still requires independent program regeneration and proof of each reached obligation.

## Implementation checks

[Implementations](../internal/condition/implementation.go) loads the selected build, validates both forms and removes only the reviewed specification guards from its private typed syntax before SSA. This matters because Go's SSA library can retain the constant-false branch. No production file is rewritten.

The scalar pilot admits acyclic, single-result, total programs with no implicit model assumptions. It refuses unsupported operations. Totality comes from the checked fragment restriction. The explicit safety roots evaluate each admitted predicate against itself, without assuming its truth. Requires safety has no input premises. Ensures uses the actual returned expression and the original input slots. A precondition-only declaration still gets a completion root. The verifier refuses partial programs before generating these roots.

[Domain checks](../internal/condition/domain.go) disclose witnesses, exhaustive emptiness or an inconclusive search. A proved implication with an empty domain gives no useful coverage. Run the [experimental Lean audit](../internal/modaudit/audit_modular.go) with
`VERGO_L3=1 go test ./internal/modaudit`. It regenerates the plan, then checks distinct claims in dependency order. It cannot issue a production receipt.

## Caller checks and replay

[Callers](../internal/condition/callers.go) starts an unannotated caller with no assumptions. It binds each required clause to the evaluated arguments under the current path. A discarded result still has a check. An explicit panic after the call keeps earlier obligations. Unsupported partial argument computations block generation. There is no claim of coverage for a blocked build.

[AuditCallers](../internal/modaudit/caller.go) regenerates and checks the closure using Lean. [Confirm](../internal/modreplay/confirm.go) tests a candidate direct violation against trusted native Go source. It checks the falsified implication, instruments one function operand in a temporary overlay and checks the observed arguments against the same requirement. It executes package initialization and caller code. Do this only with trusted packages. A stale site, multiple observations, an unobserved call or mismatched clause cannot confirm a violation.

## Checked summaries

[Summary calculus v1](../internal/condition/summary.go) checks selected pure, total, acyclic scalar implementations in dependency order. It assigns a fresh scalar slot to each evaluated contracted call. Subsequent uses share the slot. Its guarantees enter only the continuation on the same path. Each requirement is proved before introducing those facts. Missing or unsupported callees block summary mode.

[AuditSummaries](../internal/modaudit/summary.go) independently regenerates the plan, checks local implementation and site obligations, and requires an audited [Lean specialization](../internal/leanengine/bridge.go) for each imported guarantee. The bridge is conditional on the implementation theorem and site proofs. It checks the substitution into an arbitrary function's result, without expanding its body at the call. The Go planner is trusted for the correspondence of these local checks with the selected program, including exhaustive branch decomposition. Checking a single implication, a native certificate or a dependency ID cannot authorize composition. This experiment requires soundness review before promotion.

The quota control needs the first guarantee to check the second addition. A [three-level fixture](../internal/condition/testdata/summary/chain.go) keeps the leaf's subtraction out of both clients. Tests corrupt branch paths, target identity, clause bindings and dependencies.

## Using the pilot

Use a Rule for a standalone property such as an encode/decode round trip. Choose a Contract when a reviewed precondition must be established by each selected caller and the implementation must establish the guarantee. Choose a Quint Model for a sequence of events, such as a retry after a network partition.

Run these commands from the Vergo checkout with Go and Lean installed.

```sh
go build -o /tmp/vergo ./cmd/vergo
q=./internal/modcontract/testdata
/tmp/vergo status --contracts "$q/quota"
/tmp/vergo verify --contracts "$q/quota"
/tmp/vergo verify --contracts --summaries "$q/quota"
/tmp/vergo try --contracts --json "$q/quota" "$q/client" "$q/mutants"
```

The last command deliberately exits unsuccessfully. It should report four confirmed violations. In Available, guard the call with used <= limit or declare the same requirement and check all of Available's callers. Review each restriction. Adding assumptions just to silence a failure can exclude valid clients.

- Put `--contracts` first and select packages explicitly. Include packages containing transitive contracted calls. Narrowing the package list changes the claim. Exported APIs may have callers outside the selection.
- Use `--tags a,b`, `--platform linux/amd64` and `--tests` to select a build. Test declarations are always loaded. Test callers can be inventoried but unsupported extractions block verification. Native replay requires a matching host. Hold source and toolchains stable for the entire run.
- Status regenerates the inventory. Try probes direct caller implications and executes trusted Go only to confirm failing candidates. A miss means sampled. A failed replay means unproved. Neither command certifies an implementation.
- Verify checks implementations and reached requirements using Lean. Summaries opt into the separate composition audit. Invalid declarations, blocked translation, incomplete inventory, unproved claims, violations and empty or unknown domains cannot yield a successful verification. The JSON result separates discovery, implementation and caller status.
- This scalar experiment does not write production receipts. Omit the flag to return to ordinary Rule and Model workflows.

## Incremental evidence and production review

[VerifyModular](../internal/incremental/modular.go) uses L7 to cache candidate artifacts for unfolded plans under the Lean policy. Select a private cache directory or leave CacheDir empty to disable reuse. Hold the build and sources stable throughout. The checker regenerates implementations and callers, checks the current closure and revalidates the selected plans. A change to a selected callee invalidates the whole cache namespace. Every hit still requires a fresh Lean check. An independent check does not replay a native certificate.

The default [source edit test](../internal/incremental/modular_test.go) loads the standalone module with the workspace disabled, adds a caller that violates the requirement, and rejects the old inventory. It checks regeneration without Lean. The opt-in test additionally challenges a forged cache entry and checks cold and reused evidence. See [promotion criteria](design/logical-verification.md#shared-proof-paths-and-promotion-criteria).

Run `VERGO_MC8=1 go test -count=1 -v ./internal/incremental -run '^TestModular'` for the edit comparison. On Linux amd64 with Go 1.27.5 and Lean 4.22.0, the warm paired sample took 488 ms without the cache and 323 ms with it. An unrelated edit took 510 ms and 316 ms. Both reused all four candidates and audited all four again. The external-to-inline change took 631 ms and 1,095 ms, with no candidates reused. Width, callee and predicate edits also missed. The latter two left the plan unresolved. Cold and incremental decisions agreed on both supported Go versions. Single samples do not establish a general speedup.

Keep this API experimental. The CLI does not use this cache. Production promotion needs separate review of source binding, composition soundness, caller coverage and receipt policy, especially for storage and loops. There is no migration of existing evidence. Disable the cache and omit the experimental flag to return to ordinary verification.

## Operation safety

Use `vergo status --contracts --safety PACKAGE` to inspect potential faults without declaring a contract. Use `verify` in place of `status` for a Lean check of the operation implications. This mode leaves implementation and caller results unchecked. It reports path, inputs, source locations and entry premises. Any unmodeled function in the selection leaves coverage incomplete.

The [ordered checks](../internal/condition/safety.go) require nonzero divisors for unsigned byte and uint64 division and remainder. A later guard cannot discharge an earlier division. Arithmetic still wraps. Signed operations and checks depending on quotient values are blocked. The [direct view checks](../internal/condition/view.go) cover simple reads on []uint64, two-index slicing against capacity, direct pointer dereferences and a reviewed guard pattern. The model uses the length and capacity of a valid header or a nil bit. It does not prove results, alias safety or the contents of storage. Partial predicates remain outside the admitted predicate grammar.

```sh
vergo verify --contracts --safety ./internal/condition/testdata/divsafe
vergo status --contracts --safety ./internal/condition/testdata/views
```

## Advisory preconditions

Run `vergo status --contracts --suggest ./internal/condition/testdata/views` to review potential restrictions. This selects the operation inventory. It never adds a premise, edits source, runs the target or writes evidence. Review the listed callers before changing an API. Prefer a local guard when the function should accept the input.

For each safety check, [Suggest](../internal/condition/advice.go) preserves the path leading to the operation. The proposal says that if the path is taken, the operation must be safe. It can be redundant. Check sufficiency separately with `VERGO_L3=1 go test ./internal/modaudit -run TestAuditSuggestions`. A sufficient restriction need not be necessary. Empty or unknown domains require review.

- Lookup needs the unsigned index below the visible length. Window can use capacity as the upper bound.
- First needs a nonempty slice. First(nil) still panics. Process handles empty slices locally, so its guard already establishes safety.
- Go addition wraps. For byte operands, used + fee <= limit holds at (255, 1, 0). A no-wrap policy would reject that input and needs separate review.

## Pilot measurements

On Linux amd64 with Go 1.27.5 and Lean 4.22.0, one CLI run took 31.4 seconds for unfolded quota verification and 23.3 seconds for its four bridges and six local claims. All passed. The three-level chain passed with three bridges and seven local claims in 20.0 seconds. Trusted sampling and replay of the four known violations took 25.2 seconds. These are individual runs on small fixtures. They do not predict performance on a larger module.

## Loop and storage models

MC9b connects the experimental [state checks](../internal/modstate/contract.go) to N5 and N6. This is a model-only interface. The scalar CLI still blocks local markers and unsupported storage. No receipt, general mutable-source verdict or generic summary follows from these checks.

The [local fixture](../internal/modstate/testdata/local/local.go) places a guarded Invariant and Assert at the start of each visited range body. The header permits the end index. The body invariant only applies to visited elements. The [obligations](../internal/modstate/local_goals.go) cover initiation, the asserted bound, exit, back edges, progress and a per-iteration requirement after a possible continue. The supported call is a typed, read-only identity helper with a reviewed external requirement. Removing its guard leaves the zero element as a counterexample. Run `VERGO_L3=1 go test ./internal/modaudit -run TestLocalObligations` to audit the guarded case.

[BindLoop](../internal/modstate/loop.go) checks the complete reviewed Sum or Contains graph and exact induction theorem bytes. The theorem and remaining range obligations still require independent audit. [ReceiverCheck and Storage](../internal/modstate/storage.go) use explicit frames and versioned physical cells. Old reads the original symbolic entry heap. An intervening write invalidates facts about that cell through every alias, even if the bits did not change. Tests cover Withdraw after a fee and overlapping slice views.

Hold source, receiver allocation, frame, path assumptions and approved model inputs independently of the proposed checks. These narrow schemas reject unsupported effects and do not derive arbitrary traces from Go. Require a separate soundness review before expanding to general mutation or recursion.
