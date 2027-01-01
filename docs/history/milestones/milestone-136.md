# Milestone 136 — Proving rules about lists, nested loops and readers
Historical, not current behavior.

A rule can ask about a value that survives several loops. The proof needs a fact about the result of each loop that the next loop can use.

## Finding an element

The [list proofs](../../../cmd/vergo/rule_lists.lean) follow what holds at every position in a list. When a loop keeps some elements, the proof can use the condition that kept them. For a binary search it can use what the comparisons have already ruled out on either side of the remaining interval. The [pickup rules](../../../testdata/rules/shop/pickups_test.go) and [lineup rules](../../../testdata/rules/shop/lineup_test.go) exercise these cases.

## Reading a message

A helper can advance a cursor several times and return early on a short input. The [reader proofs](../../../cmd/vergo/rule_readers.lean) summarize what each call does to the cursor. The next call can use that result without repeating the proof of the helper. See the [handshake example](../../../testdata/rules/shop/examples/handshakes) and the [tests for true and false rules](../../../cmd/vergo/prove_summaries_test.go).

The [inner loop proofs](../../../cmd/vergo/rule_inside.lean) also handle loops that cut a list into pieces and pairs of loops that advance together.

## Input times

The proof step named `time_order` requires that if a is not after b and b is not after c, then a is not after c. When a proof uses it, both the text and JSON reports give the condition and a warning. The [time tests](../../../cmd/vergo/prove_times_test.go) check examples with and without it.

Go uses monotonic readings when both times have them and compares wall times otherwise. Two distinct monotonic readings can share the same wall time. A third time with that wall time and no monotonic reading compares equal to both. Even a clock that never moves backwards does not guarantee the required ordering. This proof step concerns input times only. It does not relate successive calls to `time.Now`.
