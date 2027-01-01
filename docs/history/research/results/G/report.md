# G · Integration and change controls
Historical, not current behavior.

## Two paths that reached the checker

1. Run `sh ssa.sh`. Track B loads the fixture package and emits typed SSA JSON. The Python adapter visits both acyclic branches, evaluates phi arguments in the predecessor environment and translates the supported operations into C's Code. Lean checks definitional agreement with C's reference terms for Fits, FitsRewrite and FitsWrap. It then checks the mathematical iff for both good implementations and a concrete counterexample for the third. See ssa.log. The output is regenerated in a temporary directory. This is the preferred pilot path.
2. Run `sh replay.sh`. An independent Go program parses and type-checks the single fixture file. It lowers the restricted Fits expression or recognizes its early-return rewrite. It recognizes one exact formatted Sum8 body and selects the handwritten D loop. Move uses a guard template with a checked source shape for both return branches. The generated transfer uses explicit modular arithmetic. Goals.lean proves exact acceptance, rejection and transfer for bounded inputs, then conservation for any finite list of 64-bit requests in a Lean-only fold. The fold does not come from Go. Inputs are always regenerated, with no persistent proof cache.

Both paths ran on linux/amd64, Go 1.26.12 and Lean 4.22.0. Standard axioms printed in the logs are propext, Quot.sound and, for some declarations, Classical.choice. No mathlib dependency.

## What changed

The AST replay accepted the original file, a comment edit and the early-return rewrite under the same goals. The file digest changed each time. Changing the capacity contract to strict comparison, replacing the guarded check with wrapping addition, removing the destination overflow guard and editing the imported contract all failed during Lean checking. A rejected proof is evidence of a broken proof dependency. Separate native witnesses are in fixtures and C. The migration boundary witness is A=1, B=2^64−1, n=1. A missing guard accepts and wraps B to zero.

An independent agent reproduced the initial AST run and all three generated digests from a temporary copy with empty Go caches. Review prompted tightening shell error handling so extraction failures cannot count as proof failures. The revised replay checks expected Lean error lines for the three generated-goal failures. Those line checks depend on the template layout. The SSA path was added separately.

## Assurance limits

Only the three capacity variants pass through the SSA-to-Lean adapter. The adapter assumes B's trusted, well-typed fixture JSON, uniquely named values and supported acyclic branches. It does not validate arbitrary JSON, production package selection, name collisions, or malicious input. The AST route assumes a self-contained file and fixed spelling. Its Sum8 and Move results are template evidence. Neither path proves the extraction step, the correctness of Go compilation, or a general Go-to-Lean correspondence. Do not expose these scripts as a general verifier.

Next replace template recognition for Sum8 with typed SSA loop translation. Require a checked relation between the generated loop and its invariant proof, and retain K1 as the end-to-end regression.
