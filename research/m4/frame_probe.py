"""Exercise two private helpers in the selected Go installation without editing it."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(subprocess.check_output(["go", "env", "GOROOT"], text=True).strip())
with TemporaryDirectory() as tmp:
    work = Path(tmp)
    bridge = work / "bridge.go"
    bridge.write_text("""package slices

func ProbePartial(x []uint64, a, b int) bool { return partialInsertionSortOrdered(x, a, b) }
func ProbeInsertion(x []uint64, a, b int) { insertionSortOrdered(x, a, b) }
""")
    overlay = work / "overlay.json"
    virtual = root / "src/slices/vergo_frame_probe.go"
    assert not virtual.exists()
    overlay.write_text(json.dumps({"Replace": {str(virtual): str(bridge)}}))
    main = work / "main.go"
    main.write_text("""package main

import (
    "fmt"
    "slices"
)

func main() {
    partial := func(x []uint64, a, b int) { slices.ProbePartial(x, a, b) }
    for _, test := range []struct{
        name string
        run func([]uint64, int, int)
        prefix uint64
        expected uint64
    }{
        {"insertion",  slices.ProbeInsertion, 9, 9},
        {"partial",    partial,   9, 1},
        {"partial",    partial,   0, 0},
    } {
        x := []uint64{test.prefix, 2, 3, 1}
        for i := uint64(4); i <= 50; i++ { x = append(x, i) }
        x = append(x, 99)
        test.run(x, 1, 51)
        fmt.Printf("%s [1:51] prefix %d -> %v suffix %d\\n", test.name, test.prefix, x[:4], x[51])
        if x[0] != test.expected || x[51] != 99 { panic("revisit the frame assumptions") }
    }

    // Each pair consumes one repair step. On exhausting the budget,
    // the helper returns false without a final check for sortedness.
    for _, test := range []struct {
        width, inversions int
        flag, changed, sorted bool
    }{
        {49, 1, false, false, false},
        {50, 4, true,  true,  true},
        {50, 5, false, true,  true},
        {50, 6, false, true,  false},
    } {
        x := []uint64{0}
        for i := 1; i <= test.width; i++ { x = append(x, uint64(i)) }
        x = append(x, 99)
        for i := 0; i < test.inversions; i++ {
            j := 1 + 3*i
            x[j], x[j+1] = x[j+1], x[j]
        }
        before := slices.Clone(x)
        hi := test.width + 1
        flag := slices.ProbePartial(x, 1, hi)
        changed := !slices.Equal(x, before)
        sorted := slices.IsSorted(x[1:hi])
        fmt.Printf("width=%d inversions=%d flag=%t changed=%t sorted=%t\\n",
            test.width, test.inversions, flag, changed, sorted)
        if flag != test.flag || changed != test.changed || sorted != test.sorted {
            panic("revisit partial insertion postconditions")
        }
        slices.Sort(x[1:hi])
        slices.Sort(before[1:hi])
        if !slices.Equal(x, before) { panic("permutation or exterior changed") }
    }
}
""")
    subprocess.run(["go", "run", "-overlay", str(overlay), str(main)], check=True)
