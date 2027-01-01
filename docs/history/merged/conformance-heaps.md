# Compare pointers and slice windows
Historical, not current behavior.

Use explicit cases when equal values can hide a difference in sharing. For
example, a function might return the right data from a copy when callers
expect a view into the original slice. Each case builds independent Go
and Lean inputs from the same object table. Only logical IDs cross the
process boundary.

Select a single package function with the auto Lean profile. Save the cases
in a module-relative file and run from the module root. As with other
[native checks](../../native-conformance.md), run trusted code in an isolated job.

```sh
vergo conform -target update -heap cases.json --json
```

## Pointers

For [Update](../../../testdata/conformance/m16_memory/probes.go), each object is
a Cell with N and Tag in declaration order. Roots select objects by
one-based index, with zero reserved for nil. Args supplies the trailing
scalar parameters. Use canonical decimal strings or "true" and "false"
for all value leaves.

```json
{
  "version": 1,
  "cases": [
    {"id":"shared", "objects":[["7","9"]], "roots":[1,1], "args":["3"]},
    {"id":"distinct", "objects":[["7","9"],["7","9"]], "roots":[1,2], "args":["3"]},
    {"id":"nil", "objects":[["7","9"]], "roots":[0,1], "args":["3"]}
  ]
}
```

The first call writes through both pointers to the same cell, so both
roots observe N = 11. The second leaves N = 10 and N = 8. Comparing the
return alone would miss a wrong write to the second cell. The artifact
records post-state in root order, with a zero record for each nil root.

## Slice windows

For [Spare](../../../testdata/conformance/m17_storage/probes.go), the following
case passes a slice with one visible cell and two spare cells.

```json
{
  "version": 1,
  "cases": [{
    "id": "tail",
    "objects": [["4","5","6","7"]],
    "windows": [{"object":1,"offset":1,"length":1,"capacity":3}]
  }]
}
```

The result shares object 1 at absolute offset 2 and exposes 6 and 7.
Specify one window per argument. Reuse an object ID for overlapping or
disjoint views of the same array. A nil window has four zeros. An empty
array referenced by a positive ID produces a non-nil empty slice.

Comparisons include every input backing cell, returned length and capacity,
and all returned cells through capacity. Borrowed inputs are read-only in
the storage model. Writes through aliases of private allocations can be
observed through the returned view. A private result gets the next object
ID with offset zero. Non-nil results with zero capacity use the same
convention because there is no addressable cell to compare.

The optional case field `surplus` specifies how many spare cells Lean
adds on each allocating append. It defaults to zero and accepts 0–64.
Go uses its own allocator. A capacity mismatch can indicate a different
growth policy. Check that assumption before diagnosing a translation error.

## Limits and replay

- Supply 1–256 unique cases with nonempty IDs up to 128 bytes. Each case
  accepts up to 16 roots and 16 reachable objects of up to 64 leaves each.
- Choose either pointers to one local flat record type with scalar arguments
  and results, or borrowed `[]uint64` inputs and one slice result. The
  target must already lower to Vergo's record snapshot or storage model.
  Maps, cycles, nested pointers, methods and generic targets are excluded.
- An invalid graph stops the batch before either runner starts. Panic,
  rejection or runner failure makes the run incomplete. Exit codes are
  0 for agreement, 1 for divergence and 2 for incomplete execution.
- Each completed platform writes a version 1 `heap` artifact, including
  successful runs. Inspect `heap_first` for the first mismatch. Run
  `vergo replay FILE --json` with the reported artifact path. Replay
  requires the original build, contract, model and plan. It reports how
  many records reproduced and compares Go with both saved and current Lean.
  Heap mode does not support shrinking, export or drift overrides.

These cases test the generated implementation on concrete inputs. Use
`vergo verify` separately to check a proof.
