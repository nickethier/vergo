"""Require native witnesses, stale receipts, validated mutations and rejected proofs."""
from pathlib import Path
import shutil
import sys
import tempfile

from replay import FIXTURE, PACKAGE, WIDTHS, prepare

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.bbolt_challenges import prove
from research.m7.challenge import Replay, replace_once, require

CASES = (
    ("signedness", "Read", "i < 0", "uint(i) < 0",
     "_, found := Read(nil, -1); return !found"),
    ("bounds", "Read", "i >= len(s)", "i > len(s)",
     "_, found := Read(nil, 0); return !found"),
    ("tuple", "Split", "x / y, x % y", "x % y, x / y",
     "q, r := Split(7, 3); return q == 2 && r == 1"),
    ("poststate", "Inc", "return old", "_ = old; return s[i]",
     "s := []uint64{7}; return Inc(s, 0, 3) == 7 && s[0] == 10"),
)


def run(binary, root):
    replay = Replay(binary, None)
    base = root / "baseline"
    base.mkdir()
    prepare(base)
    baseline = prove(replay, base, "baseline", {name.lower(): name for _, name, *_ in CASES})
    for label, name, old, new, body in CASES:
        module = root / label
        shutil.copytree(base, module)
        fixture = module / FIXTURE
        replace_once(fixture / "probes.go", old, new)
        (fixture / "witness_test.go").write_text(f"""package composition
import "testing"
func witness() (ok bool) {{
    defer func() {{ if recover() != nil {{ ok = false }} }}()
    {body}
}}
func TestWitness(t *testing.T) {{
    if witness() {{ t.Fatal("mutation survived") }}
}}
""")
        for arch in WIDTHS:
            out = replay.run(module, label, ["go", "test", "-count=1", "-v", FIXTURE], arch=arch)
            require("--- PASS: TestWitness" in out, f"{label}/{arch}: missing witness")
        replay.regression(module, label, baseline, {name}, package=PACKAGE)
        print(f"Passed {label}", flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: challenge.py VERGO_BINARY")
    with tempfile.TemporaryDirectory() as temp:
        run(Path(sys.argv[1]).resolve(strict=True), Path(temp))
