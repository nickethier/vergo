# Milestone 22 — Panic, defer and recovery
Historical, not current behavior.

The adapted [conformance package](../../../testdata/conformance/m22_unwind) proves two properties of Go functions with one exclusively accessible, non-nil pointer to a uint64. Both contracts quantify over the initial cell, the code and a failure flag. Arithmetic wraps modulo 2⁶⁴.

* **Cleanup** snapshots the cell as a deferred argument, registers a second closure, then writes the code. Whether the function returns the code or panics with it, the final cell equals twice the code plus the original cell. Reversing the calls or evaluating the argument at exit would change this value.
* **Recover** saves the original cell in a named result and writes 7 to the cell. On panic, the inner defer consumes the payload, adds it to the saved result and increments the cell by 3. The outer defer then adds the final cell to the result. The recovered result is the original cell plus the code plus 10. On ordinary return the result is 8 and the cell remains 7.

## Execution and trust

The frontend specializes acyclic SSA paths, recording direct anonymous deferred calls and following them in reverse registration order. SSA operands are immutable, including deferred arguments. Captured addresses share a store with the enclosing function's result and the caller's cell. RunDefers resumes at the next instruction. On explicit panic, a successful direct recover clears the active payload and the remaining defers run before control passes to the SSA recovery block.

Version 10 uses ordinary typed branches and returns. Eval and Lean both expose a four-tuple of panic flag, uint64 payload, uint64 result and final cell. The inactive payload or result is zero. The flag distinguishes a panic carrying zero from successful return. Errors during extraction or validation have no such outcome. The unwind-outcome adapter and the pointer assumption are bound into rendering receipts.

Lean checks the executable model against the quoted, specialized IR and separately proves the two contracts. SSA construction and the symbolic execution that produces that IR remain trusted. The scope is one frame, one pointer, additional bool or uint64 parameters, a single uint64 result and explicit uint64 panics. Nested panics, nested deferrals, indirect recovery through helpers, other payload types, implicit faults, loops and arbitrary call graphs are outside this boundary. Existing writers keep their earlier restrictions.

## Replay

Run with Lean on PATH from the repository root.

```sh
go test -count=1 ./cmd/vergo ./internal/core -run 'Unwind|TestConformance/m22'
```

On linux/386 and linux/amd64 the oracle compares 18 native outcomes per function with Eval and generated Lean, including zero payloads and wraparound. Erasing the rendered panic payload while holding the quotation fixed breaks agreement. The Go mutations keep translation valid and break the frozen contracts. With initial cell 9, code 4 and failure enabled, tripling instead of doubling leaves 21 instead of 17, and adding an extra unit during recovery returns 24 instead of 23. The suite also checks blocker codes and freshness after mutation.
