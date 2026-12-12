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

func ProbePartial(x []uint64, a, b int) { partialInsertionSortOrdered(x, a, b) }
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
    for _, test := range []struct{
        name string
        run func([]uint64, int, int)
        prefix uint64
        expected uint64
    }{
        {"insertion",  slices.ProbeInsertion, 9, 9},
        {"partial",    slices.ProbePartial,   9, 1},
        {"partial",    slices.ProbePartial,   0, 0},
    } {
        x := []uint64{test.prefix, 2, 3, 1}
        for i := uint64(4); i <= 50; i++ { x = append(x, i) }
        x = append(x, 99)
        test.run(x, 1, 51)
        fmt.Printf("%s [1:51] prefix %d -> %v suffix %d\\n", test.name, test.prefix, x[:4], x[51])
        if x[0] != test.expected || x[51] != 99 { panic("revisit the frame assumptions") }
    }
}
""")
    subprocess.run(["go", "run", "-overlay", str(overlay), str(main)], check=True)
