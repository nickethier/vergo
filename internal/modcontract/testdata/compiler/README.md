# MC2 guarded marker experiment

Run `python3 internal/modcontract/testdata/compiler/compare.py` from the
repository root with the desired Go toolchain on PATH and a working native
race toolchain. The script builds temporary modules using the checkout's
[contract package](../../../../pkg/contract/contract.go). It extracts
`littleEndian.PutUint64`, `Uvarint` and `Compact` from GOROOT and adds a
scalar `Remaining` control. Both variants have identical signatures and
callers. Only the guarded variant imports the package and adds a leading
block like this one.

```go
if contract.Spec {
    var c contract.C
    c.Requires(used <= limit)
    c.Ensures(result == limit-used)
}
```

The slice and generic cases exercise the Go compiler beyond Vergo's scalar
predicate subset. Their inclusion implies no proof support.

## Observations

Go 1.26.12 and 1.27.5 produced the same results on Linux.

| Build | amd64 function and caller text | arm64 cross-compiled text |
| --- | --- | --- |
| Optimized | Identical | Identical |
| No inlining (`-l`) | Identical | Identical |
| Debug (`-N -l`) | Identical | Identical |
| Race (`-race`) | Identical | Unmeasured |
| Coverage (`-cover`) | All nine symbols changed | All nine symbols changed |

All measured builds preserved escape diagnostics and inlining decisions.
Optimized inlining costs were 67 for PutUint64, 68 for Uvarint, 80 for
Compact's generic body and 4 for Remaining. Compact stayed exactly at the
budget. Each amd64 test measured zero allocations per call in both variants
using `testing.AllocsPerRun` with 1,000 runs per target and direct caller.
There were no arm64 runtime measurements.

The comparison uses `go tool objdump` on package archives. It keeps encoded
instructions and relocation records, dropping source positions and archive
addresses. It includes the generic body and concrete wrapper for Compact.
It checks `-m=2` decisions, costs and escape summaries after removing source
locations. The script reports coverage separately because Go instruments
source blocks before eliminating the false branch. On amd64, Remaining
went from four coverage relocations to five, and its caller gained one
on both toolchains. No marker references survived in the disassembly.
These measurements do not guarantee identical linked binaries, build
metadata or results on other compilers.
