# Direct standard library coverage
Historical, not current behavior.

The four-package scan at `0083baa` uses the installed Go sources for strings, slices, cmp and maps. Each row is a separate Linux target. The previous baseline was 33/212 and 34/214, with 18 exported candidates each. The extra candidate was already present before adding the two contracts here.

| Go | Arch | Symbols | Concrete selector | Signature accepted | Extracted | Valid IR | Emitted | Exported | Exported agreement | New contracts |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.26.12 | 386 | 212 | 200 | 82 | 34 | 34 | 34 | 19 | 19 | 2 |
| 1.26.12 | amd64 | 212 | 200 | 82 | 34 | 34 | 34 | 19 | 19 | 2 |
| 1.27.5 | 386 | 214 | 202 | 83 | 35 | 35 | 35 | 19 | 19 | 2 |
| 1.27.5 | amd64 | 214 | 202 | 83 | 35 | 35 | 35 | 19 | 19 | 2 |

A concrete selector can still fail signature checks. Extraction includes IR validation in the loader, so the 48 extraction failures in each row cannot be subdivided from scan output alone. No candidate failed rendering. Agreement counts require a successful separate Lean validation for each exported candidate. Private helpers are excluded from this count. The contract column counts only the two new proofs.

- **cmp** uses Compare and Less instantiated with uint64.
- **slices** uses BinarySearch, Compare, Contains, Equal, Index, IsSorted, Max, Min, Reverse and Sort instantiated with []uint64 and uint64.
- **strings** uses CutPrefix, CutSuffix, HasPrefix, HasSuffix, LastIndexByte, TrimPrefix and TrimSuffix.
- **maps** has no exported candidate in the default scan.

## Blockers by Go feature

Each blocked symbol's first blocker, grouped by the Go feature that `vergo scan` reports for it. The features and their test-backed status are listed in [Go language coverage](../../language-coverage.md). Counts are the same on 386 and amd64, and include private helpers.

| Feature | Go 1.26.12 | Go 1.27.5 |
|---|---:|---:|
| [`func.closure`](../../language-coverage.md) | 49 | 49 |
| [`func.method`](../../language-coverage.md) | 39 | 39 |
| [`type.pointer`](../../language-coverage.md) | 19 | 18 |
| [`func.call`](../../language-coverage.md) | 15 | 15 |
| [`func.generic`](../../language-coverage.md) | 14 | 15 |
| [`type.slice`](../../language-coverage.md) | 14 | 14 |
| [`type.string`](../../language-coverage.md) | 7 | 7 |
| [`func.variadic`](../../language-coverage.md) | 5 | 5 |
| [`stmt.for`](../../language-coverage.md) | 4 | 4 |
| [`expr.slice`](../../language-coverage.md) | 3 | 3 |
| [`builtin.len`](../../language-coverage.md) | 2 | 2 |
| [`type.interface`](../../language-coverage.md) | 2 | 2 |
| [`builtin.cap`](../../language-coverage.md) | 1 | 1 |
| [`expr.composite_literal`](../../language-coverage.md) | 1 | 1 |
| [`expr.conversion`](../../language-coverage.md) | 1 | 1 |
| [`type.struct`](../../language-coverage.md) | 1 | 1 |
| [`type.unsafe_pointer`](../../language-coverage.md) | 1 | 1 |
| [`type.array`](../../language-coverage.md) | 0 | 1 |
| Total blocked | 178 | 179 |

Closures (mostly callback parameters such as `func(E) bool`) and methods on pointer receivers with unsupported fields account for half of the blocked symbols. To refresh the counts, run this from a module outside the repository with the chosen Go toolchain:

```sh
GOTOOLCHAIN=go1.26.12 vergo scan --json strings slices cmp maps | jq .result.stats.feature_counts
```

## Direct contracts

[CutPrefix](../../../stdlib/strings/CutPrefix.lean) and [CutSuffix](../../../stdlib/strings/CutSuffix.lean) specify the remaining bytes and match flag, including misses and empty affixes. Suffix subtraction requires the input length to fit the target signed int. Both proofs load installed strings functions directly, including their internal Go callees.

The [oracle](../../../internal/core/stdlib_cuts_test.go) compares target-native Go, fresh and JSON-restored IR, executable Lean and interpreted quotation on 11 cases per function, including NUL and invalid UTF-8. A [source mutation](../../../internal/core/cut_mutation_test.go) swaps the forwarding calls in memory. Both mutated translations still agree with their IR. On input "ab" and affix "a" the expected prefix result is ("b", true) and the expected suffix result is ("ab", false). Lean proves each mutant disagrees with its expected answer. Independent [backend mutations](../../../internal/core/control_mutation_test.go) force a false match flag in executable Lean alone and must break agreement.

## Remaining probes

| Direct target | First blocker | Separate evidence excluded from direct counts |
|---|---|---|
| slices.Compact | Too many live values at the loop header (k) | — |
| strings.Count | Loop-carried string s | — |
| slices.Grow | cap(s) | — |
| slices.Repeat | Live make S at the loop header | — |
| slices.IndexFunc | Callback argument func(E) bool | [Three byte-slice wrappers](../milestones/milestone-44-indexfunc.md) with known predicates |
| slices.Delete | Three-index slice | [One private-copy wrapper](../milestones/milestone-44-delete.md) with explicit bounds |
| strings.Compare | Missing SSA body for abigen_runtime_cmpstring | [Independent cmp.Compare[string] reference](milestones/milestone-44-compare.md) |
| maps.Clone | No default generic instance. At the baseline the explicit Boolean-key instance stops at the map result. | [Native checks and explicit probe](../milestones/milestone-44-clone.md). Since [#75](https://github.com/nickethier/vergo/issues/75) merged, it advances to interface conversion. The runtime helper lacks a Go body. |

## Replay

Use Lean 4.22.0 and a Linux host able to run 386 and amd64 binaries. Run once per Go version with that toolchain first on PATH. Build the CLI for the host before selecting each target.

```sh
go build -o /tmp/vergo ./cmd/vergo
for arch in 386 amd64
do
  GOOS=linux GOARCH="$arch" /tmp/vergo scan --json strings slices cmp maps > "scan-$arch.json"
  python3 - "$arch" <<'PY'
import collections, json, os, subprocess, sys
arch = sys.argv[1]
with open(f"scan-{arch}.json") as f:
    packages = json.load(f)["result"]["packages"]
rows = [(p["package"], s) for p in packages for s in p["symbols"]]
print(arch, len(rows), sum(bool(s.get("concrete_selector")) for _, s in rows))
print(collections.Counter(s.get("failed_stage", "candidate") for _, s in rows))
passed = 0
for pkg, s in rows:
    if s["status"] != "candidate" or not s["selector"][0].isupper():
        continue
    cmd = ["/tmp/vergo", "validate", "-pkg", pkg, "-func", s["concrete_selector"], "-profile", "auto"]
    result = json.loads(subprocess.check_output(cmd, env=dict(os.environ, GOOS="linux", GOARCH=arch)))
    assert result["status"] == "translation_validated", s["qualified_name"]
    passed += 1
print("exported agreements", passed)
PY
done
go test -tags stdlib -count=1 ./cmd/vergo ./internal/core -run '^Test(StdlibCuts|InstalledCuts|CutSourceMutations)$'
go test -count=1 ./internal/core -run '^TestControlAgreementMutants$/lost_Cut'
```
