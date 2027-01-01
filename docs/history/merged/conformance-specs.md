# Independent Lean specifications
Historical, not current behavior.

A translation can match native Go exactly and still implement the wrong rule.
Use an executable oracle to check both sets of observations independently.
The oracle is a separate Lean file. It runs in a temporary project without
the implementation or its proof. Run only trusted Lean and Go in isolation.

From the repository root with Vergo installed, try the
[quota reference](../../../testdata/module/verify/TakeOracle.lean).

```sh
cd testdata/module
vergo conform -target take -oracle verify/TakeOracle.lean -samples 100 -seed 42 --json
```

## Write a reference for a single call

Supply one self-contained module under the target's module root. Define
`admit : List String → Bool` and
`accepts : List String → String → List String → List String → Bool`.
The argument order follows the [wire format](../../native-conformance.md).

- `admit inputs` selects the test domain before either backend runs. Each
  input is a canonical decimal or boolean string. The receiver comes first.
  Record fields appear in declaration order. For Take the list is
  `[remaining, requested]`. The example parses both numbers as Lean naturals.
  A request exceeding the balance is an admissible call with a false result.
- `accepts inputs status results state` checks one observation. For
  `"returned"`, results contain flattened return values in Go order. State
  contains flattened synthetic receiver updates. Take returns a value copy,
  so `Take(30)` on 100 yields `["70", "true"]` and empty state.
  For `"panic"`, both lists are empty because panic details are unavailable
  in the Lean model. Model rejection or fuel exhaustion makes the check
  incomplete. Those pairs never reach the oracle.

The example computes a deterministic result and compares it with the
projection. For multiple legal outcomes, encode a relation directly. This
example accepts either choice on a function returning a single integer.

```lean
def admit (_ : List String) : Bool := true

def accepts (_ : List String) (status : String)
    (results state : List String) : Bool :=
  status == "returned" && state.isEmpty &&
    (results == ["2"] || results == ["3"])
```

Keep both definitions pure. Admission evaluates a batch of up to ten times
the requested sample count. Only the prefix through the last needed
admission counts toward attempts. An insufficient number of admitted cases
makes the run incomplete.

## Read the report

The platform's `mismatched` count measures exact Go versus Lean differences.
The nested `oracle` report records the source digest, checked count, violations
per backend, cases violating both, and the first violation with input and
both observations. Shared violations contribute to both backend counts.

| Example | Platform status | Oracle status |
| --- | --- | --- |
| Both satisfy the specification and agree | passed | passed |
| Both take an incorrect equality branch and agree | oracle_violation | violated |
| Results differ but the relation allows both | diverged | passed |
| Only one backend violates the relation | diverged | violated |

Either a differential mismatch or a specification violation causes exit 1.
Incomplete runs still take precedence with exit 2. The first oracle violation
is included inline in JSON. The differential replay file only describes an
actual difference between the backends.

The existing proof fields describe the manifest contract. An arbitrary
executable oracle has no audited connection to that contract. Its
`proof_link` is `missing` and `refinement` is `unchecked` even when the contract
has a fresh proof. A passing sample supplies no universal refinement claim.
