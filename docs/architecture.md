# Architecture

This page describes the production path. The proposed L0–L8 design is in [logical verification](design/logical-verification.md). That design is not the production path. Production Lean verification remains authoritative.

## Current path

Vergo loads typed Go, builds SSA and lowers the selected program in [core](../internal/core). The [rule workflow](rules.md) can find a concrete failure in Go before proving anything. For proofs, Vergo renders the model and contract in Lean, checks the expected theorem and audits its axioms. The [obligations packet](contributor/obligations.md) identifies sites for authors.

The standard-library proofs use the same [SSA loader](../internal/core/load.go), [typed IR](../internal/core/ir.go), [Go evaluator](../internal/core/eval.go) and [Lean interpreter](../internal/core/Interpreter.lean).

A program records the target word width, argument and result types, typed loop slots, entry tree, optional step tree and direct callees. The [validator](../internal/core/validate.go) checks types, slot scope, call signatures, control shape, size limits and [check dominance](../internal/core/effects.go).

## What Lean checks

The executable model exposes ordinary definitions so proofs can use rewriting and induction. A second rendering quotes typed applications, branches and results. The shared interpreter evaluates these expressions. For a loop, Lean checks entry and step agreement and proves agreement at every fuel by induction before checking the public function. Acyclic functions have a direct agreement theorem.

Both paths still use the same normalized IR, type layout, callee numbering, wrapping-sum recognition, fuel policy and Lean primitives. Agreement cannot detect a mistake shared by both paths. Go loading, specialization, normalization, representation choices, quotation, interpreter semantics, the contract and Lean environment remain trusted. The proof does not cover compiled machine code.

## Module boundaries

Each check runs Lean in a fresh directory with a pinned toolchain and import path. The [project builder](../cmd/vergo/project.go) creates Model, Target, Contract, Proof and Audit modules, plus helper modules when a proof needs them.

Vergo wraps contract declarations in `namespace Contract` and proof declarations in `namespace Proof`. Audit checks `Proof.proved` against `Contract.Contract`. The final module prints the transitive axioms of the checked theorem. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

Lean modules can execute code with the user's permissions. Review sources and isolate untrusted agents outside this process.

## Coverage of Go

[Go language coverage](language-coverage.md) is generated from the current probes. It lists floating-point values as supported. Floating-point arithmetic, generics and `goto` are partial. Use that page, not an older checkpoint, when you need the current subset.

Hosts that cannot execute linux/386 binaries need a runner named `go_linux_386_exec`, such as QEMU i386.
