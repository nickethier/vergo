# ContractGo · Vergo discussion 384

Standalone language experiment in a nested Go module. It changes no Vergo
commands. It asks what a compiler could establish from ordinary control flow,
which facts developers have to supply, and what a failed proof means.

## Try it

From a Vergo checkout on branch `feature/384-contractgo-slices` run the
following with a 64-bit Go toolchain (1.23+), Go sources, the Z3 executable
on PATH, Bash and Python 3. No Lean installation is needed. For example,
install Z3 with `brew install z3` on macOS or `sudo apt install z3` on Ubuntu.

```sh
cd experiments/contractgo
export GOWORK=off
go version
z3 --version
go build -o contractgo .
./contractgo examples/ranges.goc count.o
./contractgo examples/window.goc window.o
go tool objdump count.o
```

Try a failure. The next command should exit nonzero. The precondition permits
a negative index. Add `0 <= i &&` before `i < len(s)` in a copy and retry.

```sh
./contractgo examples/badindex.goc bad.o
```

Run all three suites independently. Each script builds a temporary copy.

```sh
bash test.sh
bash safety.sh
python3 stdlib.py
```

To try the safety checker on ordinary Go with no annotations, force it on
with `./contractgo -check file.go file.o`. Without -check, files with no bare
@ token go directly to go tool compile. A successful pass-through carries no
verification claim. Use fresh output names to avoid stale objects. Stock Go
tools cannot parse the dialect. For the original signature prototype use
`./contractgo migrate examples/old.goc > converted.goc` first.

## What to look for

- [ranges.goc](examples/ranges.goc) uses a value and an index, a loop
  invariant and a signed termination measure. Both continue and normal
  completion must reestablish the invariant. The index is used only in
  specifications, so erasure substitutes a blank binding.
- [window.goc](examples/window.goc) restricts a slice's capacity with a
  third index, then uses a callee's checked guarantee to relate the result
  to the original backing array.
- [exits.goc](examples/exits.goc) demonstrates nested requirements, exit
  guarantees, break and continue. [skip.goc](examples/skip.goc) deliberately
  skips a necessary update.
- [safety.sh](safety.sh) checks 17 small programs, including invalid slice
  bounds, guard ordering, remainder by zero, shifts, a contract predicate
  that can itself panic and unsupported writes.
- [test.sh](test.sh) covers 40 fixtures (16 accepts and 24 expected
  rejections). It compares selected instruction bytes to ordinary Go and
  checks that grouping the annotations preserves the proof messages.
- Optional `bash corpus.sh` rebuilds the non-cgo standard library twice
  and compares package hashes using sha256sum. This separate compatibility
  test exercises ordinary pass-through only.

## Standard-library experiment

[stdlib.py](stdlib.py) reads source bodies from the installed GOROOT,
isolates each in a temporary package and always uses -check. It fails if the
expected source patterns drift or a result changes. Exact run output is in
[stdlib-results.txt](stdlib-results.txt). Go 1.26.12 and 1.27.5 on linux/amd64
with Z3 5.5.0 produced the same outcomes over 34 cases per version.

| Sources | Count | What the checker needed |
|---|---:|---|
| internal/bytealg IndexByte and Count, slices Equal and Index | 4 | No annotation. The range bound and Equal's length check suffice. |
| internal/bytealg LastIndexByte | 1 | Add an upper bound i < len(s) to the reverse loop. |
| slices Min and Max | 2 | Require nonempty input to exclude the documented panic and preserve i >= 1 at the loop header. |
| encoding/binary Uint16, Uint32 and Uint64 in both byte orders | 6 | Require at least 2, 4 or 8 bytes respectively. |

The bytealg cases use generic Go source bodies, even where the installed
architecture uses assembly. The slices signatures are specialized to []int.
Binary readers become free functions with the unused endian receiver
removed. Executable body statements are unchanged for the positive cases.
The 13 successful variants discharged 57 checks, including induction steps.
This measures safety in the modeled domain. It does not establish the
mathematical extremum, byte order or search result.

The remaining cases include 11 attempts with missing assumptions or loop
facts and 10 negative controls. The harness weakens Equal's length check,
accesses i+1 in Index, allows the end index in Min and Max, and weakens the
six buffer preconditions by one byte. It separately compiles and runs all
ten controls as ordinary Go with chosen witnesses and checks that each panics
with an index error. These are intentional changes to the test inputs or
programs, not bugs in Go.

## Semantics and limits

`@requires` and `@ensures` at function entry govern direct callers and
explicit returns. Function postconditions use entry parameters. At nested
block or branch entry, requirements must be proved from the current state.
Local guarantees are checked on modeled exits. `@assert` at a statement
position establishes a fact. Individual declarations and `@contract { ... }`
use the same representation. Use Go semicolons or line breaks between clauses.

A loop check proves initialization and preservation for an arbitrary header
state with fresh values for potentially modified variables. Without explicit
invariants it keeps only stable facts and built-in range facts. A fresh range
index denotes the next position, including len on normal exit. The value is
available only in the body. Range bindings are immutable in this subset.
A break retains its actual state. Optional `@decreases` must strictly decrease
on back edges, staying nonnegative for int. Other checks are partial correctness.

The checker uses 64-bit signed int and unsigned 8/16/32/64-bit arithmetic.
Slices have symbolic length, capacity, base offset and immutable array reads.
Element access must be below length. Explicit high bounds may reach capacity.
Signed negative indices fail the unsigned comparison against an int-sized bound.
Division and remainder require a nonzero divisor. Signed shift counts must be
nonnegative. Explicit panic statements must be unreachable. Go short-circuit
guards apply to predicates as well as execution.

The verifier is a restricted single-file, import-free research prototype.
It supports numeric inputs and slices, one scalar result, numeric direct calls,
simple assignments, branches and conditional or slice range loops. It rejects
unsupported constructs including writes through slices, pointer mutation,
recursion, methods, concurrency and shadowing of tracked locals. Only range
variables have special handling for unused bindings after erasure.
No package-wide contract discovery, runtime fallback or Lean certificates.
Z3 is trusted. Solver models abstract allocation limits and report scalar and
slice-header inputs only. They are not automatically replayed. Failures after
loop abstraction or a modular call are conservatively unproved. Unknown,
unsupported or timed-out checks block compilation. Temporary marker names and
approximate columns can appear in diagnostics. Use trusted inputs only.
