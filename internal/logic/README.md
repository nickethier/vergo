# L1 implementation contract

Follow [the v1 format and RuleOverflow vector](../../docs/logical-ir.md). The production package uses only the Go standard library. All top-level lists have at most MaxItems entries. Wrap ErrLimit for excessive list or wire sizes. Use iterative traversals.

- canonical(Spec) (Spec, error) validates even dead nodes and returns owned canonical data. Reject duplicate dependencies and sort the rest.
- encode(Spec) []byte accepts canonical data. Decode([]byte) (*Obligation, error) checks lengths and versions, calls New and compares bytes.
- (*Obligation).Eval(inputs []uint64) (bool, error) evaluates the implication at one assignment. Validate inputs even if the claim holds vacuously. Bool uses 0 or 1. Evaluation never discharges dependencies or constitutes proof.
- Provenance, dependency resolution and root completeness belong outside claim bytes. L2 builds the plan from current sources.
