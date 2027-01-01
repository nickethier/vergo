# Milestone 20 — Function values and closures
Historical, not current behavior.

[Sort3](../../../testdata/conformance/m20_closures/probes.go) is a project fixture.
It passes an anonymous comparator that closes over the caller's direction
flag to a three-input sorting network. The helper calls its function
parameter at each compare-exchange. The [contract](../../../testdata/conformance/m20_closures/verify/Sort3.lean)
requires both adjacent inequalities in the selected direction and membership
in the six permutations of the input tuple. This handles duplicates and
excludes implementations that discard values. The [proof](../../../testdata/conformance/m20_closures/verify/Sort3Proof.lean)
covers all natural numbers and both directions, including the entire uint64
domain. The target has fixed arity and makes no claim about general slice sorting.

## Translation boundary

The trusted SSA frontend recognizes a single known package function or
literal, directly invoked or supplied as a helper's last parameter. The
helper may only call that parameter directly. Each helper specialization
has its own callee entry so two call sites can choose different functions.
The callback body is lowered from its SSA instructions. Calls in acyclic
value control retain their ordered checks even when SSA lacks a static callee.

Go captures variables by reference. [Closure conversion](../../../internal/core/closure.go)
checks the address uses of each local, requires initialization on the path
to construction, rejects additional stores, and permits only loads of the
corresponding free variable. Those checks allow each captured integer or
boolean to travel by value, in SSA binding order. A closure's environment is
appended to both specialized signatures and passed through the helper
to the callback. The existing call IR records code identity, actual arguments
and effects. Validation checks argument count and types, and evaluation and
both Lean paths use ordinary calls. No wire format change is required.
Lean agreement checks the emitted model against the quoted IR. It relies on
the Go frontend's resolution and capture checks.

Unknown and nil functions, mutable or escaping cells, pointer environments,
method values, and general higher-order arguments are outside this rule.
Callback and helper boundaries are scalar. Faults still propagate through
the call graph, as tested with division by a captured zero.
[Milestone 94](milestone-94.md) later added method values and literals that
change a variable, as in `Mutable`.

## Replay

Run from the repository root with Go and Lean on PATH.

```sh
go test -count=1 ./internal/core -run '^TestClosure'
go test -count=1 ./cmd/vergo -run '^TestConformance$/^m20_closures$'
```

The oracle compares native Go, IR evaluation, executable Lean and interpreted
Lean for 18 inputs per architecture, including ties, all strict orderings
and full-width values. It separately drops an environment argument to test
validation and reverses the executable's captured flag while preserving the
quotation to test agreement. The conformance suite checks discovery,
translation, proof and evidence freshness on linux/386 and linux/amd64.
Reversing the Go comparator flag sorts (2,1,3) ascending when descending was
requested. The changed code must still translate while the original proof
fails. Without Lean the native and IR checks and discovery remain available.
