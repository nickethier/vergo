"""Test a candidate partitionOrdered contract against the installed Go source."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(subprocess.check_output(["go", "env", "GOROOT"], text=True).strip())
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    bridge = work / "bridge.go"
    bridge.write_text("""package slices

func ProbePartition(x []uint64, lo, hi, p int) (int, bool) {
    return partitionOrdered(x, lo, hi, p)
}
""")
    virtual = root / "src/slices/vergo_partition_probe.go"
    assert not virtual.exists()
    overlay = work / "overlay.json"
    overlay.write_text(json.dumps({"Replace": {str(virtual): str(bridge)}}))
    main = work / "main.go"
    main.write_text(r"""package main

import (
    "fmt"
    "math"
    "slices"
)

var total, flagged, changed int

func check(xs []uint64, lo, hi, p int) {
    ys := slices.Clone(xs)
    pivot := xs[p]
    // After parking the pivot, the initial scans cross exactly when
    // every smaller value precedes every greater-or-equal value.
    parked := slices.Clone(xs)
    parked[lo], parked[p] = parked[p], parked[lo]
    expect, seenGE, rank := true, false, lo
    for _, x := range parked[lo+1:hi] {
        if x >= pivot {
            seenGE = true
        } else {
            rank++
            if seenGE { expect = false }
        }
    }
    mid, flag := slices.ProbePartition(ys, lo, hi, p)
    fail := func() {
        panic(fmt.Sprintf("%v [%d,%d) p=%d -> %v mid=%d flag=%t want mid=%d flag=%t",
            xs, lo, hi, p, ys, mid, flag, rank, expect))
    }
    if flag != expect || mid != rank || ys[mid] != pivot ||
        !slices.Equal(xs[:lo], ys[:lo]) || !slices.Equal(xs[hi:], ys[hi:]) { fail() }
    for _, x := range ys[lo:mid] { if x >= pivot { fail() } }
    for _, x := range ys[mid+1:hi] { if x < pivot { fail() } }
    total++
    if flag {
        flagged++
        parked[lo], parked[mid] = parked[mid], parked[lo]
        if !slices.Equal(ys, parked) { fail() }
        if !slices.Equal(xs, ys) { changed++ }
    }
    slices.Sort(parked[lo:hi])
    slices.Sort(ys[lo:hi])
    if !slices.Equal(ys, parked) { fail() }
}

func visit(xs []uint64) {
    for lo := range xs {
        for hi := lo+1; hi <= len(xs); hi++ {
            for p := lo; p < hi; p++ { check(xs, lo, hi, p) }
        }
    }
    if len(xs) < 6 {
        for _, x := range []uint64{0, 1, math.MaxUint64} { visit(append(xs, x)) }
    }
}

func main() {
    visit(nil)
    fmt.Printf("cases=%d flagged=%d flagged_with_changed_contents=%d\n", total, flagged, changed)
}
""")
    subprocess.run(["go", "run", "-overlay", str(overlay), str(main)], check=True)
